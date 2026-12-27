//! Contract symbol table, type metadata, alias resolution, and multi-instance / collection classification.

use std::collections::{BTreeMap, BTreeSet, VecDeque};

use zork_ir::mir::{
    MirBlock, MirField, MirFunction, MirModule, MirStmt, MirTerminator, MirType, MirValue,
};

use crate::expr::{as_dotted_name, from_mir_value, split_index_chain, ExprAst, UnaryOp};

#[derive(Debug, Clone)]
pub struct VerifyParam {
    pub name: String,
    pub ty: MirType,
    #[allow(dead_code)]
    pub is_mut: bool,
    #[allow(dead_code)]
    pub is_resource: bool,
}

#[derive(Debug, Clone)]
pub enum VerifyInstr {
    Assign { target: ExprAst, value: ExprAst },
    Let { name: String, value: ExprAst },
    If {
        cond: ExprAst,
        then_effects: Vec<VerifyInstr>,
        else_effects: Vec<VerifyInstr>,
    },
    Transfer { amount: ExprAst, from: ExprAst, to: ExprAst },
    Mint { amount: ExprAst, to: ExprAst },
    Burn { amount: ExprAst, from: ExprAst },
    Create { type_name: String },
    Destroy { target: ExprAst },
    ExternalCall { target: String },
    CallWithArgs { target: String, args: Vec<ExprAst> },
    Ensure { #[allow(dead_code)] expr: ExprAst },
    Fail { #[allow(dead_code)] reason: String },
    Return { value: Option<ExprAst> },
}

#[derive(Debug, Clone)]
pub struct VerifyInit {
    pub params: Vec<VerifyParam>,
    pub requires: Vec<ExprAst>,
    pub effects: Vec<VerifyInstr>,
}

#[derive(Debug, Clone)]
pub struct VerifyAction {
    pub name: String,
    pub params: Vec<VerifyParam>,
    pub requires: Vec<ExprAst>,
    pub effects: Vec<VerifyInstr>,
}

#[derive(Debug, Clone)]
pub struct VerifyHelper {
    pub params: Vec<VerifyParam>,
    #[allow(dead_code)]
    pub ret_ty: Option<MirType>,
    pub effects: Vec<VerifyInstr>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum ValueKind {
    Unsigned { bits: Option<u16>, enum_variants: Option<usize> },
    Signed { bits: Option<u16> },
    Bool,
    Array { elem: Box<ValueKind>, len: Option<u64> },
    Map { val: Box<ValueKind> },
}

impl ValueKind {
    pub fn smt_sort(&self) -> String {
        match self {
            ValueKind::Unsigned { .. } | ValueKind::Signed { .. } => "Int".to_string(),
            ValueKind::Bool => "Bool".to_string(),
            ValueKind::Array { elem, .. } | ValueKind::Map { val: elem } => {
                format!("(Array Int {})", elem.smt_sort())
            }
        }
    }

    pub fn is_unsigned(&self) -> bool {
        matches!(self, ValueKind::Unsigned { .. })
    }

    pub fn is_collection(&self) -> bool {
        matches!(self, ValueKind::Array { .. } | ValueKind::Map { .. })
    }

    pub fn default_smt_zero(&self) -> String {
        match self {
            ValueKind::Unsigned { .. } | ValueKind::Signed { .. } => "0".to_string(),
            ValueKind::Bool => "false".to_string(),
            ValueKind::Array { elem, .. } | ValueKind::Map { val: elem } => {
                format!(
                    "((as const (Array Int {})) {})",
                    elem.smt_sort(),
                    elem.default_smt_zero()
                )
            }
        }
    }
}

#[derive(Debug, Clone)]
pub struct StateVar {
    pub sym: String,
    pub record_name: String,
    pub field_name: String,
    pub kind: ValueKind,
    pub is_multi_instance: bool,
    pub default_expr: Option<ExprAst>,
}

pub struct ContractModel {
    pub records: BTreeMap<String, Vec<MirField>>,
    pub resource_records: BTreeSet<String>,
    pub multi_instance_records: BTreeSet<String>,
    pub use_auflia: bool,
    pub state_vars: Vec<StateVar>,
    pub state_var_map: BTreeMap<String, StateVar>,
    /// Maps alias like `config.quorum`, `sub.amount`, `supply` -> canonical `StateVar.sym`
    pub alias_to_sym: BTreeMap<String, String>,
    /// Maps alias like `config` or `sub` -> `record_name` (when unambiguous)
    pub record_alias_to_type: BTreeMap<String, String>,
    pub enum_variants: BTreeMap<(String, String), usize>,
    pub enum_sizes: BTreeMap<String, usize>,
    pub consts: BTreeMap<String, (ExprAst, ValueKind)>,
    pub roles: BTreeMap<String, ExprAst>,
    pub init: Option<VerifyInit>,
    pub helpers: BTreeMap<String, VerifyHelper>,
    pub action_ensures: BTreeMap<String, Vec<ExprAst>>,
    pub has_any_ensures: bool,
    pub actions: Vec<VerifyAction>,
}

pub fn mir_type_to_kind(
    ty: &MirType,
    raw_ty: Option<&str>,
    enum_sizes: &BTreeMap<String, usize>,
) -> Option<ValueKind> {
    if let Some(rt) = raw_ty {
        let t = rt.trim();
        if t == "Bps" {
            return Some(ValueKind::Unsigned {
                bits: None,
                enum_variants: None,
            });
        }
        if let Some(&n) = enum_sizes.get(t) {
            return Some(ValueKind::Unsigned {
                bits: Some(8),
                enum_variants: Some(n),
            });
        }
    }
    match ty {
        MirType::Bool => Some(ValueKind::Bool),
        MirType::Address => Some(ValueKind::Unsigned {
            bits: None,
            enum_variants: None,
        }),
        MirType::Uint(bits) => Some(ValueKind::Unsigned {
            bits: Some(*bits),
            enum_variants: None,
        }),
        MirType::Int(bits) => Some(ValueKind::Signed { bits: Some(*bits) }),
        MirType::Amount { bits, .. } => Some(ValueKind::Unsigned {
            bits: Some(*bits),
            enum_variants: None,
        }),
        MirType::Map { value, .. } => {
            let val_kind = mir_type_to_kind(value, None, enum_sizes).unwrap_or(
                ValueKind::Unsigned {
                    bits: None,
                    enum_variants: None,
                },
            );
            Some(ValueKind::Map {
                val: Box::new(val_kind),
            })
        }
        MirType::Array { elem, len } => {
            let elem_kind = mir_type_to_kind(elem, None, enum_sizes).unwrap_or(
                ValueKind::Unsigned {
                    bits: None,
                    enum_variants: None,
                },
            );
            Some(ValueKind::Array {
                elem: Box::new(elem_kind),
                len: Some(*len),
            })
        }
        MirType::List(elem) => {
            let elem_kind = mir_type_to_kind(elem, None, enum_sizes).unwrap_or(
                ValueKind::Unsigned {
                    bits: None,
                    enum_variants: None,
                },
            );
            Some(ValueKind::Array {
                elem: Box::new(elem_kind),
                len: None,
            })
        }
        MirType::Record(name) => {
            if name == "Bps" {
                Some(ValueKind::Unsigned {
                    bits: None,
                    enum_variants: None,
                })
            } else {
                enum_sizes.get(name).map(|&n| ValueKind::Unsigned {
                    bits: Some(8),
                    enum_variants: Some(n),
                })
            }
        }
        MirType::String | MirType::Bytes | MirType::Unit => None,
    }
}

fn value_kind_for_field(
    field: &MirField,
    enum_sizes: &BTreeMap<String, usize>,
) -> Option<ValueKind> {
    if field.key_ty.is_some() {
        let val = field
            .val_ty
            .as_deref()
            .and_then(|vt| enum_sizes.get(vt).map(|&n| ValueKind::Unsigned { bits: Some(8), enum_variants: Some(n) }))
            .or_else(|| match &field.ty {
                MirType::Map { value, .. } => {
                    mir_type_to_kind(value, field.val_ty.as_deref(), enum_sizes)
                }
                _ => None,
            })
            .unwrap_or(ValueKind::Unsigned {
                bits: None,
                enum_variants: None,
            });
        return Some(ValueKind::Map { val: Box::new(val) });
    }
    if field.array_len.is_some() {
        let elem = field
            .val_ty
            .as_deref()
            .and_then(|vt| enum_sizes.get(vt).map(|&n| ValueKind::Unsigned { bits: Some(8), enum_variants: Some(n) }))
            .or_else(|| match &field.ty {
                MirType::Array { elem, .. } => {
                    mir_type_to_kind(elem, field.val_ty.as_deref(), enum_sizes)
                }
                _ => None,
            })
            .unwrap_or(ValueKind::Unsigned {
                bits: None,
                enum_variants: None,
            });
        return Some(ValueKind::Array {
            elem: Box::new(elem),
            len: field.array_len,
        });
    }
    if let Some(k) = mir_type_to_kind(&field.ty, Some(&field.raw_ty), enum_sizes) {
        return Some(k);
    }
    if let Some(bits) = field.bits {
        return if field.is_signed {
            Some(ValueKind::Signed { bits: Some(bits) })
        } else {
            Some(ValueKind::Unsigned {
                bits: Some(bits),
                enum_variants: enum_sizes.get(&field.raw_ty).copied(),
            })
        };
    }
    None
}

fn convert_params(
    params: &[(String, MirType, bool)],
    resource_records: &BTreeSet<String>,
) -> Vec<VerifyParam> {
    params
        .iter()
        .map(|(name, ty, is_mut)| {
            let is_resource = match ty {
                MirType::Record(r) => resource_records.contains(r),
                _ => false,
            };
            VerifyParam {
                name: name.clone(),
                ty: ty.clone(),
                is_mut: *is_mut,
                is_resource,
            }
        })
        .collect()
}

fn lower_mir_fn_cfg(
    func: &MirFunction,
    extract_leading_requires: bool,
) -> (Vec<ExprAst>, Vec<VerifyInstr>) {
    let mut requires = Vec::new();
    let mut effects = Vec::new();
    if func.blocks.is_empty() {
        return (requires, effects);
    }

    let mut declared_locals: BTreeSet<String> = func
        .params
        .iter()
        .map(|(n, _, _)| n.clone())
        .collect();
    let mut tmp_env: BTreeMap<String, MirValue> = BTreeMap::new();
    let mut visited = BTreeSet::new();
    lower_cfg_from(
        &func.blocks,
        0,
        None,
        extract_leading_requires,
        &mut requires,
        &mut effects,
        &mut declared_locals,
        &mut tmp_env,
        &mut visited,
    );
    (requires, effects)
}

fn subst_mir_value(v: &MirValue, env: &BTreeMap<String, MirValue>) -> MirValue {
    match v {
        MirValue::Local(name) => env.get(name).cloned().unwrap_or_else(|| v.clone()),
        MirValue::Field { base, field } => MirValue::Field {
            base: base.clone(),
            field: field.clone(),
        },
        MirValue::Index { base, index } => MirValue::Index {
            base: Box::new(subst_mir_value(base, env)),
            index: Box::new(subst_mir_value(index, env)),
        },
        MirValue::MapLiteral(entries) => MirValue::MapLiteral(
            entries
                .iter()
                .map(|(k, val)| (subst_mir_value(k, env), subst_mir_value(val, env)))
                .collect(),
        ),
        MirValue::ArrayLiteral(items) => {
            MirValue::ArrayLiteral(items.iter().map(|i| subst_mir_value(i, env)).collect())
        }
        MirValue::Not(inner) => MirValue::Not(Box::new(subst_mir_value(inner, env))),
        MirValue::BitNot { inner, ty } => MirValue::BitNot {
            inner: Box::new(subst_mir_value(inner, env)),
            ty: ty.clone(),
        },
        MirValue::Binary { op, lhs, rhs } => MirValue::Binary {
            op: *op,
            lhs: Box::new(subst_mir_value(lhs, env)),
            rhs: Box::new(subst_mir_value(rhs, env)),
        },
        _ => v.clone(),
    }
}

fn mir_value_root_field(v: &MirValue) -> Option<&str> {
    match v {
        MirValue::Field { field, .. } => Some(field.as_str()),
        MirValue::Index { base, .. } => mir_value_root_field(base),
        _ => None,
    }
}

fn mir_value_references_local(v: &MirValue, name: &str) -> bool {
    match v {
        MirValue::Local(n) => n == name,
        MirValue::Field { base, .. } => base == name,
        MirValue::Index { base, index } => {
            mir_value_references_local(base, name) || mir_value_references_local(index, name)
        }
        MirValue::MapLiteral(entries) => entries.iter().any(|(k, val)| {
            mir_value_references_local(k, name) || mir_value_references_local(val, name)
        }),
        MirValue::ArrayLiteral(items) => items.iter().any(|i| mir_value_references_local(i, name)),
        MirValue::Not(inner) | MirValue::BitNot { inner, .. } => mir_value_references_local(inner, name),
        MirValue::Binary { lhs, rhs, .. } => {
            mir_value_references_local(lhs, name) || mir_value_references_local(rhs, name)
        }
        _ => false,
    }
}

fn mir_value_references_field(v: &MirValue, field_name: &str) -> bool {
    match v {
        MirValue::Field { field, .. } => field == field_name,
        MirValue::Index { base, index } => {
            mir_value_references_field(base, field_name)
                || mir_value_references_field(index, field_name)
        }
        MirValue::MapLiteral(entries) => entries.iter().any(|(k, val)| {
            mir_value_references_field(k, field_name)
                || mir_value_references_field(val, field_name)
        }),
        MirValue::ArrayLiteral(items) => {
            items.iter().any(|i| mir_value_references_field(i, field_name))
        }
        MirValue::Not(inner) | MirValue::BitNot { inner, .. } => {
            mir_value_references_field(inner, field_name)
        }
        MirValue::Binary { lhs, rhs, .. } => {
            mir_value_references_field(lhs, field_name)
                || mir_value_references_field(rhs, field_name)
        }
        _ => false,
    }
}

fn mir_value_has_storage_read(v: &MirValue) -> bool {
    match v {
        MirValue::Field { .. } | MirValue::Index { .. } => true,
        MirValue::MapLiteral(entries) => entries
            .iter()
            .any(|(k, val)| mir_value_has_storage_read(k) || mir_value_has_storage_read(val)),
        MirValue::ArrayLiteral(items) => items.iter().any(mir_value_has_storage_read),
        MirValue::Not(inner) | MirValue::BitNot { inner, .. } => mir_value_has_storage_read(inner),
        MirValue::Binary { lhs, rhs, .. } => {
            mir_value_has_storage_read(lhs) || mir_value_has_storage_read(rhs)
        }
        _ => false,
    }
}

fn materialize_clobbered_tmps<F>(
    tmp_env: &mut BTreeMap<String, MirValue>,
    declared_locals: &mut BTreeSet<String>,
    out: &mut Vec<VerifyInstr>,
    should_materialize: F,
) where
    F: Fn(&MirValue) -> bool,
{
    let clobbered: Vec<(String, MirValue)> = tmp_env
        .iter()
        .filter(|(_, v)| should_materialize(v))
        .map(|(k, v)| (k.clone(), v.clone()))
        .collect();
    for (name, val) in clobbered {
        tmp_env.remove(&name);
        declared_locals.insert(name.clone());
        out.push(VerifyInstr::Let {
            name,
            value: from_mir_value(&val),
        });
    }
}

fn is_deferred_tmp(name: &str) -> bool {
    name.starts_with("__tmp_") && !name.ends_with("_ret")
}

#[allow(clippy::too_many_arguments)]
fn lower_cfg_from(
    blocks: &[MirBlock],
    start_bb: usize,
    stop_bb: Option<usize>,
    mut extract_leading_requires: bool,
    requires: &mut Vec<ExprAst>,
    out: &mut Vec<VerifyInstr>,
    declared_locals: &mut BTreeSet<String>,
    tmp_env: &mut BTreeMap<String, MirValue>,
    visited: &mut BTreeSet<usize>,
) {
    let mut cur = start_bb;
    loop {
        if stop_bb == Some(cur) || cur >= blocks.len() || !visited.insert(cur) {
            break;
        }
        let bb = &blocks[cur];
        for stmt in &bb.stmts {
            match stmt {
                MirStmt::Require { cond, reason, .. } => {
                    let cond_ast = from_mir_value(&subst_mir_value(cond, tmp_env));
                    if extract_leading_requires && out.is_empty() {
                        requires.push(cond_ast);
                    } else {
                        out.push(VerifyInstr::If {
                            cond: ExprAst::Unary {
                                op: UnaryOp::Not,
                                expr: Box::new(cond_ast),
                            },
                            then_effects: vec![VerifyInstr::Fail {
                                reason: reason
                                    .clone()
                                    .unwrap_or_else(|| "require failed".to_string()),
                            }],
                            else_effects: vec![],
                        });
                    }
                }
                MirStmt::Assign { target, value } => {
                    let subst_val = subst_mir_value(value, tmp_env);
                    if let MirValue::Local(name) = target {
                        if is_deferred_tmp(name) {
                            tmp_env.insert(name.clone(), subst_val);
                            continue;
                        }
                    }
                    extract_leading_requires = false;
                    let val_ast = from_mir_value(&subst_val);
                    match target {
                        MirValue::Local(name) => {
                            materialize_clobbered_tmps(tmp_env, declared_locals, out, |v| {
                                mir_value_references_local(v, name)
                            });
                            if !declared_locals.contains(name) {
                                declared_locals.insert(name.clone());
                                out.push(VerifyInstr::Let {
                                    name: name.clone(),
                                    value: val_ast,
                                });
                            } else {
                                out.push(VerifyInstr::Assign {
                                    target: ExprAst::Ident(name.clone()),
                                    value: val_ast,
                                });
                            }
                        }
                        _ => {
                            let target_subst = subst_mir_value(target, tmp_env);
                            if let Some(field_name) = mir_value_root_field(&target_subst) {
                                let field_name = field_name.to_string();
                                materialize_clobbered_tmps(tmp_env, declared_locals, out, |v| {
                                    mir_value_references_field(v, &field_name)
                                });
                            } else {
                                materialize_clobbered_tmps(
                                    tmp_env,
                                    declared_locals,
                                    out,
                                    mir_value_has_storage_read,
                                );
                            }
                            out.push(VerifyInstr::Assign {
                                target: from_mir_value(&target_subst),
                                value: val_ast,
                            });
                        }
                    }
                }
                MirStmt::CheckedBinOp {
                    dst, op, lhs, rhs, ..
                } => {
                    let subst_lhs = subst_mir_value(lhs, tmp_env);
                    let subst_rhs = subst_mir_value(rhs, tmp_env);
                    let bin_val = MirValue::Binary {
                        op: *op,
                        lhs: Box::new(subst_lhs),
                        rhs: Box::new(subst_rhs),
                    };
                    if is_deferred_tmp(dst) {
                        tmp_env.insert(dst.clone(), bin_val);
                        continue;
                    }
                    extract_leading_requires = false;
                    let value_ast = from_mir_value(&bin_val);
                    materialize_clobbered_tmps(tmp_env, declared_locals, out, |v| {
                        mir_value_references_local(v, dst)
                    });
                    if declared_locals.contains(dst) {
                        out.push(VerifyInstr::Assign {
                            target: ExprAst::Ident(dst.clone()),
                            value: value_ast,
                        });
                    } else {
                        declared_locals.insert(dst.clone());
                        out.push(VerifyInstr::Let {
                            name: dst.clone(),
                            value: value_ast,
                        });
                    }
                }
                MirStmt::Transfer { amount, from, to } => {
                    extract_leading_requires = false;
                    let amount_a = from_mir_value(&subst_mir_value(amount, tmp_env));
                    let from_a = from_mir_value(&subst_mir_value(from, tmp_env));
                    let to_a = from_mir_value(&subst_mir_value(to, tmp_env));
                    materialize_clobbered_tmps(
                        tmp_env,
                        declared_locals,
                        out,
                        mir_value_has_storage_read,
                    );
                    out.push(VerifyInstr::Transfer {
                        amount: amount_a,
                        from: from_a,
                        to: to_a,
                    });
                }
                MirStmt::Mint { amount, to } => {
                    extract_leading_requires = false;
                    let amount_a = from_mir_value(&subst_mir_value(amount, tmp_env));
                    let to_a = from_mir_value(&subst_mir_value(to, tmp_env));
                    materialize_clobbered_tmps(
                        tmp_env,
                        declared_locals,
                        out,
                        mir_value_has_storage_read,
                    );
                    out.push(VerifyInstr::Mint {
                        amount: amount_a,
                        to: to_a,
                    });
                }
                MirStmt::Burn { amount, from } => {
                    extract_leading_requires = false;
                    let amount_a = from_mir_value(&subst_mir_value(amount, tmp_env));
                    let from_a = from_mir_value(&subst_mir_value(from, tmp_env));
                    materialize_clobbered_tmps(
                        tmp_env,
                        declared_locals,
                        out,
                        mir_value_has_storage_read,
                    );
                    out.push(VerifyInstr::Burn {
                        amount: amount_a,
                        from: from_a,
                    });
                }
                MirStmt::Create { type_name } => {
                    extract_leading_requires = false;
                    out.push(VerifyInstr::Create {
                        type_name: type_name.clone(),
                    });
                }
                MirStmt::Destroy { target } => {
                    extract_leading_requires = false;
                    let target_a = from_mir_value(&subst_mir_value(target, tmp_env));
                    materialize_clobbered_tmps(
                        tmp_env,
                        declared_locals,
                        out,
                        mir_value_has_storage_read,
                    );
                    out.push(VerifyInstr::Destroy { target: target_a });
                }
                MirStmt::ExternalCall { target, args, .. } => {
                    extract_leading_requires = false;
                    let args_a: Vec<ExprAst> = args
                        .iter()
                        .map(|a| from_mir_value(&subst_mir_value(a, tmp_env)))
                        .collect();
                    materialize_clobbered_tmps(tmp_env, declared_locals, out, |_| true);
                    if args_a.is_empty() {
                        out.push(VerifyInstr::ExternalCall {
                            target: target.clone(),
                        });
                    } else {
                        out.push(VerifyInstr::CallWithArgs {
                            target: target.clone(),
                            args: args_a,
                        });
                    }
                }
                MirStmt::Emit { .. } => {}
            }
        }

        match &bb.terminator {
            MirTerminator::Return(val) => {
                out.push(VerifyInstr::Return {
                    value: val
                        .as_ref()
                        .map(|v| from_mir_value(&subst_mir_value(v, tmp_env))),
                });
                break;
            }
            MirTerminator::Revert(msg) => {
                out.push(VerifyInstr::Fail {
                    reason: msg.clone(),
                });
                break;
            }
            MirTerminator::RevertError(err) => {
                out.push(VerifyInstr::Fail {
                    reason: err.name.clone(),
                });
                break;
            }
            MirTerminator::Jump(next) => {
                cur = *next;
            }
            MirTerminator::Branch {
                cond,
                then_bb,
                else_bb,
            } => {
                extract_leading_requires = false;
                let cond_ast = from_mir_value(&subst_mir_value(cond, tmp_env));
                let join = find_join_block(blocks, *then_bb, *else_bb, stop_bb);
                let mut then_effects = Vec::new();
                let mut else_effects = Vec::new();
                let mut then_locals = declared_locals.clone();
                let mut else_locals = declared_locals.clone();
                let mut then_tmps = tmp_env.clone();
                let mut else_tmps = tmp_env.clone();
                let mut then_visited = visited.clone();
                let mut else_visited = visited.clone();
                let mut dummy_req = Vec::new();

                lower_cfg_from(
                    blocks,
                    *then_bb,
                    join,
                    false,
                    &mut dummy_req,
                    &mut then_effects,
                    &mut then_locals,
                    &mut then_tmps,
                    &mut then_visited,
                );
                lower_cfg_from(
                    blocks,
                    *else_bb,
                    join,
                    false,
                    &mut dummy_req,
                    &mut else_effects,
                    &mut else_locals,
                    &mut else_tmps,
                    &mut else_visited,
                );

                out.push(VerifyInstr::If {
                    cond: cond_ast,
                    then_effects,
                    else_effects,
                });

                for loc in then_locals.intersection(&else_locals) {
                    declared_locals.insert(loc.clone());
                }

                if let Some(j) = join {
                    cur = j;
                } else {
                    break;
                }
            }
        }
    }
}

fn find_join_block(
    blocks: &[MirBlock],
    then_bb: usize,
    else_bb: usize,
    stop_bb: Option<usize>,
) -> Option<usize> {
    let reach_then = bfs_reachable(blocks, then_bb, stop_bb);
    let reach_else = bfs_reachable(blocks, else_bb, stop_bb);
    reach_then.into_iter().find(|b| reach_else.contains(b))
}

fn bfs_reachable(blocks: &[MirBlock], start: usize, stop_bb: Option<usize>) -> Vec<usize> {
    let mut seen = BTreeSet::new();
    let mut order = Vec::new();
    let mut queue = VecDeque::new();
    queue.push_back(start);
    while let Some(id) = queue.pop_front() {
        if stop_bb == Some(id) || id >= blocks.len() || !seen.insert(id) {
            continue;
        }
        order.push(id);
        match &blocks[id].terminator {
            MirTerminator::Jump(next) => queue.push_back(*next),
            MirTerminator::Branch {
                then_bb, else_bb, ..
            } => {
                queue.push_back(*then_bb);
                queue.push_back(*else_bb);
            }
            MirTerminator::Return(_)
            | MirTerminator::Revert(_)
            | MirTerminator::RevertError(_) => {}
        }
    }
    order
}

pub fn ast_root_ident(ast: &ExprAst) -> Option<&str> {
    match ast {
        ExprAst::Ident(name) => Some(name.as_str()),
        ExprAst::FieldAccess { base, .. } | ExprAst::Index { base, .. } => ast_root_ident(base),
        _ => None,
    }
}

fn scan_instrs_for_multi_instance(
    instrs: &[VerifyInstr],
    param_types: &BTreeMap<&str, &MirType>,
    records: &BTreeMap<String, Vec<MirField>>,
    multi: &mut BTreeSet<String>,
) {
    for instr in instrs {
        match instr {
            VerifyInstr::Create { type_name } => {
                if records.contains_key(type_name) {
                    multi.insert(type_name.clone());
                }
            }
            VerifyInstr::Destroy { target } => {
                if let Some(base) = ast_root_ident(target) {
                    if let Some(MirType::Record(ty)) = param_types.get(base) {
                        if records.contains_key(ty) {
                            multi.insert(ty.clone());
                        }
                    }
                }
            }
            VerifyInstr::If {
                then_effects,
                else_effects,
                ..
            } => {
                scan_instrs_for_multi_instance(then_effects, param_types, records, multi);
                scan_instrs_for_multi_instance(else_effects, param_types, records, multi);
            }
            _ => {}
        }
    }
}

fn count_param_record_types(
    params: &[VerifyParam],
    records: &BTreeMap<String, Vec<MirField>>,
    multi: &mut BTreeSet<String>,
) {
    let mut counts: BTreeMap<&str, usize> = BTreeMap::new();
    for p in params {
        if let MirType::Record(name) = &p.ty {
            if records.contains_key(name) {
                *counts.entry(name.as_str()).or_insert(0) += 1;
            }
        }
    }
    for (ty, c) in counts {
        if c >= 2 {
            multi.insert(ty.to_string());
        }
    }
}

impl ContractModel {
    pub fn build(mir: &MirModule) -> Self {
        let mut enum_variants = BTreeMap::new();
        let mut enum_sizes = BTreeMap::new();
        for e in &mir.metadata.enums {
            enum_sizes.insert(e.name.clone(), e.variants.len());
            for (idx, v) in e.variants.iter().enumerate() {
                enum_variants.insert((e.name.clone(), v.clone()), idx);
            }
        }

        let mut records = BTreeMap::new();
        let mut resource_records = BTreeSet::new();
        for rec in &mir.metadata.records {
            records.insert(rec.name.clone(), rec.fields.clone());
            if rec.is_resource {
                resource_records.insert(rec.name.clone());
            }
        }

        let init = mir.init.as_ref().map(|f| {
            let params = convert_params(&f.params, &resource_records);
            let (requires, effects) = lower_mir_fn_cfg(f, true);
            VerifyInit {
                params,
                requires,
                effects,
            }
        });

        let mut actions = Vec::new();
        let mut helpers = BTreeMap::new();
        for f in &mir.functions {
            let params = convert_params(&f.params, &resource_records);
            if f.is_action {
                let (requires, mut effects) = lower_mir_fn_cfg(f, true);
                let ensures = mir
                    .metadata
                    .action_ensures
                    .get(&f.name)
                    .cloned()
                    .unwrap_or_default();
                for e in &ensures {
                    effects.push(VerifyInstr::Ensure { expr: e.clone() });
                }
                actions.push(VerifyAction {
                    name: f.name.clone(),
                    params,
                    requires,
                    effects,
                });
            } else {
                let (_, effects) = lower_mir_fn_cfg(f, false);
                helpers.insert(
                    f.name.clone(),
                    VerifyHelper {
                        params,
                        ret_ty: if f.ret_ty == MirType::Unit {
                            None
                        } else {
                            Some(f.ret_ty.clone())
                        },
                        effects,
                    },
                );
            }
        }

        // Detect multi-instance records
        let mut multi_instance_records = BTreeSet::new();
        if let Some(init_fn) = &init {
            count_param_record_types(&init_fn.params, &records, &mut multi_instance_records);
            let ptypes: BTreeMap<&str, &MirType> = init_fn
                .params
                .iter()
                .map(|p| (p.name.as_str(), &p.ty))
                .collect();
            scan_instrs_for_multi_instance(
                &init_fn.effects,
                &ptypes,
                &records,
                &mut multi_instance_records,
            );
        }
        for action in &actions {
            count_param_record_types(&action.params, &records, &mut multi_instance_records);
            let ptypes: BTreeMap<&str, &MirType> = action
                .params
                .iter()
                .map(|p| (p.name.as_str(), &p.ty))
                .collect();
            scan_instrs_for_multi_instance(
                &action.effects,
                &ptypes,
                &records,
                &mut multi_instance_records,
            );
        }
        for helper in helpers.values() {
            count_param_record_types(&helper.params, &records, &mut multi_instance_records);
            let ptypes: BTreeMap<&str, &MirType> = helper
                .params
                .iter()
                .map(|p| (p.name.as_str(), &p.ty))
                .collect();
            scan_instrs_for_multi_instance(
                &helper.effects,
                &ptypes,
                &records,
                &mut multi_instance_records,
            );
        }

        // Build state variables and alias mappings
        let mut state_vars = Vec::new();
        let mut state_var_map = BTreeMap::new();
        let mut alias_to_sym = BTreeMap::new();
        let mut record_alias_to_type = BTreeMap::new();
        let mut bare_counts: BTreeMap<String, usize> = BTreeMap::new();
        let mut has_collections = false;

        for rec in &mir.metadata.records {
            let is_multi = multi_instance_records.contains(&rec.name);
            record_alias_to_type.insert(rec.name.clone(), rec.name.clone());
            record_alias_to_type.insert(rec.name.to_lowercase(), rec.name.clone());
            for f in &rec.fields {
                let Some(kind) = value_kind_for_field(f, &enum_sizes) else {
                    continue;
                };
                if kind.is_collection() {
                    has_collections = true;
                }
                let sym = format!("{}_{}", rec.name.to_lowercase(), f.name);
                let sv = StateVar {
                    sym: sym.clone(),
                    record_name: rec.name.clone(),
                    field_name: f.name.clone(),
                    kind,
                    is_multi_instance: is_multi,
                    default_expr: f.default.clone(),
                };
                state_vars.push(sv.clone());
                state_var_map.insert(sym.clone(), sv);

                alias_to_sym.insert(format!("{}.{}", rec.name, f.name), sym.clone());
                alias_to_sym.insert(
                    format!("{}.{}", rec.name.to_lowercase(), f.name),
                    sym.clone(),
                );
                alias_to_sym.insert(sym.clone(), sym);
                *bare_counts.entry(f.name.clone()).or_insert(0) += 1;
            }
        }

        // 1. Bind `init` parameter aliases (highest precedence among param aliases).
        let mut init_bound_params: BTreeSet<String> = BTreeSet::new();
        if let Some(init_fn) = &init {
            for p in &init_fn.params {
                if let MirType::Record(rec_name) = &p.ty {
                    if let Some(fields) = records.get(rec_name) {
                        init_bound_params.insert(p.name.clone());
                        record_alias_to_type.insert(p.name.clone(), rec_name.clone());
                        for f in fields {
                            let sym = format!("{}_{}", rec_name.to_lowercase(), f.name);
                            if state_var_map.contains_key(&sym) {
                                alias_to_sym.insert(format!("{}.{}", p.name, f.name), sym);
                            }
                        }
                    }
                }
            }
        }

        // 2. Collect parameter aliases across actions and helpers for unambiguous resolution.
        let mut param_candidates: BTreeMap<String, BTreeSet<String>> = BTreeMap::new();
        for p in actions
            .iter()
            .flat_map(|a| a.params.iter())
            .chain(helpers.values().flat_map(|h| h.params.iter()))
        {
            if let MirType::Record(rec_name) = &p.ty {
                if records.contains_key(rec_name) {
                    param_candidates
                        .entry(p.name.clone())
                        .or_default()
                        .insert(rec_name.clone());
                }
            }
        }

        for (pname, rec_tys) in &param_candidates {
            if init_bound_params.contains(pname) {
                continue;
            }
            if rec_tys.len() == 1 {
                let rec_ty = rec_tys.iter().next().expect("non-empty");
                record_alias_to_type
                    .entry(pname.clone())
                    .or_insert_with(|| rec_ty.clone());
                if let Some(fields) = records.get(rec_ty) {
                    for f in fields {
                        let sym = format!("{}_{}", rec_ty.to_lowercase(), f.name);
                        if state_var_map.contains_key(&sym) {
                            alias_to_sym.insert(format!("{pname}.{}", f.name), sym);
                        }
                    }
                }
            } else {
                // Disambiguate per field name if only one candidate record has that field.
                let mut field_matches: BTreeMap<String, Vec<String>> = BTreeMap::new();
                for rec_ty in rec_tys {
                    if let Some(fields) = records.get(rec_ty) {
                        for f in fields {
                            let sym = format!("{}_{}", rec_ty.to_lowercase(), f.name);
                            if state_var_map.contains_key(&sym) {
                                field_matches
                                    .entry(f.name.clone())
                                    .or_default()
                                    .push(sym);
                            }
                        }
                    }
                }
                for (fname, syms) in field_matches {
                    if syms.len() == 1 {
                        alias_to_sym.insert(format!("{pname}.{fname}"), syms[0].clone());
                    }
                }
            }
        }

        // 3. Bare unique field names.
        for rec in &mir.metadata.records {
            for f in &rec.fields {
                if bare_counts.get(&f.name).copied().unwrap_or(0) == 1 {
                    let sym = format!("{}_{}", rec.name.to_lowercase(), f.name);
                    if state_var_map.contains_key(&sym) {
                        alias_to_sym.entry(f.name.clone()).or_insert(sym);
                    }
                }
            }
        }

        let mut consts = BTreeMap::new();
        for c in &mir.metadata.consts {
            let kind = mir_type_to_kind(&c.ty, Some(&c.raw_ty), &enum_sizes).unwrap_or(
                ValueKind::Unsigned {
                    bits: None,
                    enum_variants: None,
                },
            );
            consts.insert(c.name.clone(), (c.value.clone(), kind));
        }

        let mut roles = BTreeMap::new();
        for r in &mir.metadata.roles {
            roles.insert(r.name.clone(), r.target.clone());
        }

        let mut action_ensures: BTreeMap<String, Vec<ExprAst>> = BTreeMap::new();
        for (name, ens_list) in &mir.metadata.action_ensures {
            let entry = action_ensures.entry(name.clone()).or_default();
            for e in ens_list {
                if !entry.contains(e) {
                    entry.push(e.clone());
                }
            }
        }
        let has_any_ensures = action_ensures.values().any(|v| !v.is_empty());

        let use_auflia = !multi_instance_records.is_empty() || has_collections;

        ContractModel {
            records,
            resource_records,
            multi_instance_records,
            use_auflia,
            state_vars,
            state_var_map,
            alias_to_sym,
            record_alias_to_type,
            enum_variants,
            enum_sizes,
            consts,
            roles,
            init,
            helpers,
            action_ensures,
            has_any_ensures,
            actions,
        }
    }

    pub fn find_action(&self, name: &str) -> Option<&VerifyAction> {
        self.actions.iter().find(|a| a.name == name)
    }

    pub fn logic_name(&self) -> &'static str {
        if self.use_auflia {
            "QF_AUFLIA"
        } else {
            "QF_LIA"
        }
    }

    pub fn resolve_target_ast_sym(
        &self,
        target: &ExprAst,
        param_types: &BTreeMap<&str, &MirType>,
    ) -> Option<(String, Option<String>)> {
        let (root, _) = split_index_chain(target);
        let dotted = as_dotted_name(root)?;
        let (base, field) = dotted.split_once('.')?;
        if let Some(MirType::Record(ty)) = param_types.get(base) {
            let sym = format!("{}_{}", ty.to_lowercase(), field);
            if self.state_var_map.contains_key(&sym) {
                return Some((sym, Some(base.to_string())));
            }
        }
        if self.records.contains_key(base) {
            let sym = format!("{}_{}", base.to_lowercase(), field);
            if self.state_var_map.contains_key(&sym) {
                return Some((sym, None));
            }
        }
        if let Some(sym) = self.alias_to_sym.get(&dotted) {
            return Some((sym.clone(), Some(base.to_string())));
        }
        None
    }

    pub fn mark_mutated_field_ast(
        &self,
        target: &ExprAst,
        param_types: &BTreeMap<&str, &MirType>,
        mutated: &mut BTreeSet<String>,
    ) {
        let (root, _) = split_index_chain(target);
        let Some(dotted) = as_dotted_name(root) else {
            return;
        };
        let Some((_, field)) = dotted.split_once('.') else {
            return;
        };
        if let Some((sym, _)) = self.resolve_target_ast_sym(target, param_types) {
            mutated.insert(sym);
            return;
        }
        for (rec_name, fields) in &self.records {
            if fields.iter().any(|f| f.name == field) {
                let sym = format!("{}_{}", rec_name.to_lowercase(), field);
                if self.state_var_map.contains_key(&sym) {
                    mutated.insert(sym);
                }
            }
        }
    }

    pub fn mark_resource_balance_mutated(
        &self,
        var: &ExprAst,
        param_types: &BTreeMap<&str, &MirType>,
        mutated: &mut BTreeSet<String>,
    ) {
        let base_opt = ast_root_ident(var);
        if let Some(base) = base_opt {
            if let Some(MirType::Record(ty)) = param_types.get(base) {
                if let Some(fields) = self.records.get(ty) {
                    for f in fields {
                        let sym = format!("{}_{}", ty.to_lowercase(), f.name);
                        if self.state_var_map.contains_key(&sym)
                            && (f.raw_ty == "Amount"
                                || f.raw_ty.starts_with("Amount<")
                                || f.name == "amount"
                                || f.name == "balance")
                        {
                            mutated.insert(sym);
                        }
                    }
                    return;
                }
            }
        }
        for rec_name in &self.resource_records {
            if let Some(fields) = self.records.get(rec_name) {
                for f in fields {
                    let sym = format!("{}_{}", rec_name.to_lowercase(), f.name);
                    if self.state_var_map.contains_key(&sym)
                        && (f.raw_ty == "Amount"
                            || f.raw_ty.starts_with("Amount<")
                            || f.name == "amount"
                            || f.name == "balance")
                    {
                        mutated.insert(sym);
                    }
                }
            }
        }
    }

    pub fn collect_action_mutated_symbols(&self, action: &VerifyAction) -> BTreeSet<String> {
        let mut mutated = BTreeSet::new();
        let mut visited_calls = BTreeSet::new();
        self.collect_instrs_mutated(
            &action.effects,
            &action.params,
            &mut visited_calls,
            &mut mutated,
        );
        mutated
    }

    fn collect_instrs_mutated(
        &self,
        instrs: &[VerifyInstr],
        params: &[VerifyParam],
        visited_calls: &mut BTreeSet<String>,
        mutated: &mut BTreeSet<String>,
    ) {
        let param_types: BTreeMap<&str, &MirType> = params
            .iter()
            .map(|p| (p.name.as_str(), &p.ty))
            .collect();
        for instr in instrs {
            match instr {
                VerifyInstr::Assign { target, .. } => {
                    self.mark_mutated_field_ast(target, &param_types, mutated);
                }
                VerifyInstr::Mint { to, .. } => {
                    self.mark_resource_balance_mutated(to, &param_types, mutated);
                }
                VerifyInstr::Burn { from, .. } => {
                    self.mark_resource_balance_mutated(from, &param_types, mutated);
                }
                VerifyInstr::Transfer { from, to, .. } => {
                    self.mark_resource_balance_mutated(from, &param_types, mutated);
                    self.mark_resource_balance_mutated(to, &param_types, mutated);
                }
                VerifyInstr::Create { type_name } => {
                    if let Some(fields) = self.records.get(type_name) {
                        for f in fields {
                            let sym = format!("{}_{}", type_name.to_lowercase(), f.name);
                            if self.state_var_map.contains_key(&sym) {
                                mutated.insert(sym);
                            }
                        }
                    }
                }
                VerifyInstr::Destroy { target } => {
                    if let Some(base) = ast_root_ident(target) {
                        if let Some(MirType::Record(ty)) = param_types.get(base) {
                            if let Some(fields) = self.records.get(ty) {
                                for f in fields {
                                    let sym = format!("{}_{}", ty.to_lowercase(), f.name);
                                    if self.state_var_map.contains_key(&sym) {
                                        mutated.insert(sym);
                                    }
                                }
                            }
                        }
                    }
                }
                VerifyInstr::If {
                    then_effects,
                    else_effects,
                    ..
                } => {
                    self.collect_instrs_mutated(then_effects, params, visited_calls, mutated);
                    self.collect_instrs_mutated(else_effects, params, visited_calls, mutated);
                }
                VerifyInstr::ExternalCall { target } => {
                    self.collect_call_mutated(target, &[], &param_types, visited_calls, mutated);
                }
                VerifyInstr::CallWithArgs { target, args } => {
                    self.collect_call_mutated(target, args, &param_types, visited_calls, mutated);
                }
                _ => {}
            }
        }
    }

    fn collect_call_mutated(
        &self,
        target: &str,
        args: &[ExprAst],
        caller_param_types: &BTreeMap<&str, &MirType>,
        visited_calls: &mut BTreeSet<String>,
        mutated: &mut BTreeSet<String>,
    ) {
        if let Some(helper) = self.helpers.get(target) {
            if visited_calls.insert(format!("h:{target}")) {
                self.collect_instrs_mutated(&helper.effects, &helper.params, visited_calls, mutated);
            }
            return;
        }
        if let Some(act) = self.actions.iter().find(|a| a.name == target) {
            if visited_calls.insert(format!("a:{target}")) {
                self.collect_instrs_mutated(&act.effects, &act.params, visited_calls, mutated);
            }
            return;
        }
        // Opaque external call: mark any record arguments passed as mutated
        for arg in args {
            if let Some(base) = ast_root_ident(arg) {
                if let Some(MirType::Record(ty)) = caller_param_types.get(base) {
                    if let Some(fields) = self.records.get(ty) {
                        for f in fields {
                            let sym = format!("{}_{}", ty.to_lowercase(), f.name);
                            if self.state_var_map.contains_key(&sym) {
                                mutated.insert(sym);
                            }
                        }
                    }
                }
            }
        }
    }

    pub fn collect_mutated_symbols(&self) -> BTreeSet<String> {
        let mut mutated = BTreeSet::new();
        for action in &self.actions {
            mutated.extend(self.collect_action_mutated_symbols(action));
        }
        mutated
    }

    pub fn ast_references_any(
        &self,
        ast: &ExprAst,
        param_types: &BTreeMap<&str, &MirType>,
        forbidden: &BTreeSet<String>,
    ) -> bool {
        match ast {
            ExprAst::Ident(name) => {
                if param_types.contains_key(name.as_str()) {
                    return false;
                }
                if let Some(sym) = self.alias_to_sym.get(name) {
                    if forbidden.contains(sym) {
                        return true;
                    }
                }
                if let Some(role_target) = self.roles.get(name) {
                    return self.ast_references_any(role_target, param_types, forbidden);
                }
                false
            }
            ExprAst::FieldAccess { .. } => {
                if let Some((sym, _)) = self.resolve_target_ast_sym(ast, param_types) {
                    return forbidden.contains(&sym);
                }
                if let Some(dotted) = as_dotted_name(ast) {
                    if let Some(sym) = self.alias_to_sym.get(&dotted) {
                        return forbidden.contains(sym);
                    }
                }
                if let ExprAst::FieldAccess { base, .. } = ast {
                    self.ast_references_any(base, param_types, forbidden)
                } else {
                    false
                }
            }
            ExprAst::Index { base, index } => {
                self.ast_references_any(base, param_types, forbidden)
                    || self.ast_references_any(index, param_types, forbidden)
            }
            ExprAst::Unary { expr, .. } | ExprAst::Old(expr) => {
                self.ast_references_any(expr, param_types, forbidden)
            }
            ExprAst::Binary { left, right, .. } => {
                self.ast_references_any(left, param_types, forbidden)
                    || self.ast_references_any(right, param_types, forbidden)
            }
            ExprAst::Call { args, .. } => args
                .iter()
                .any(|a| self.ast_references_any(a, param_types, forbidden)),
            ExprAst::DictLiteral(entries) => entries.iter().any(|(k, v)| {
                self.ast_references_any(k, param_types, forbidden)
                    || self.ast_references_any(v, param_types, forbidden)
            }),
            _ => false,
        }
    }

    pub fn collect_expr_symbols(
        &self,
        ast: &ExprAst,
        param_types: &BTreeMap<&str, &MirType>,
    ) -> BTreeSet<String> {
        let mut out = BTreeSet::new();
        self.collect_ast_symbols(ast, param_types, &mut out);
        out
    }

    fn collect_ast_symbols(
        &self,
        ast: &ExprAst,
        param_types: &BTreeMap<&str, &MirType>,
        out: &mut BTreeSet<String>,
    ) {
        match ast {
            ExprAst::Ident(name) => {
                if let Some(sym) = self.alias_to_sym.get(name) {
                    out.insert(sym.clone());
                } else if let Some(role_target) = self.roles.get(name) {
                    self.collect_ast_symbols(role_target, param_types, out);
                }
            }
            ExprAst::FieldAccess { base, .. } => {
                if let Some((sym, _)) = self.resolve_target_ast_sym(ast, param_types) {
                    out.insert(sym);
                    return;
                }
                if let Some(dotted) = as_dotted_name(ast) {
                    if let Some(sym) = self.alias_to_sym.get(&dotted) {
                        out.insert(sym.clone());
                        return;
                    }
                }
                self.collect_ast_symbols(base, param_types, out);
            }
            ExprAst::Index { base, index } => {
                self.collect_ast_symbols(base, param_types, out);
                self.collect_ast_symbols(index, param_types, out);
            }
            ExprAst::Unary { expr, .. } | ExprAst::Old(expr) => {
                self.collect_ast_symbols(expr, param_types, out);
            }
            ExprAst::Binary { left, right, .. } => {
                self.collect_ast_symbols(left, param_types, out);
                self.collect_ast_symbols(right, param_types, out);
            }
            ExprAst::Call { args, .. } => {
                for a in args {
                    self.collect_ast_symbols(a, param_types, out);
                }
            }
            ExprAst::DictLiteral(entries) => {
                for (k, v) in entries {
                    self.collect_ast_symbols(k, param_types, out);
                    self.collect_ast_symbols(v, param_types, out);
                }
            }
            _ => {}
        }
    }
}
