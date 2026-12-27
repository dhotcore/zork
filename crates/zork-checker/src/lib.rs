//! Static safety checker:
//! 1. Mandatory `by` auth declaration on every action
//! 2. Compile-time Checks-Effects-Interactions (CEI) / reentrancy analysis
//! 3. Linear Move-style resource safety (no implicit double-consume / drop)
//! 4. Domain unit consistency (`Amount<T, decimals: N>`)
//! 5. Lowering verified AST -> `MirModule`

use std::collections::{HashMap, HashSet};

pub mod lower_mir;
pub mod security;

use zork_diagnostics::{Diagnostic, Severity};
use zork_ir::mir::MirModule;
use zork_syntax::ast::*;

pub fn check_program(program: &Program) -> Result<Vec<MirModule>, Vec<Diagnostic>> {
    let mut modules = Vec::new();
    let mut diags = Vec::new();
    for contract in &program.contracts {
        match check_contract_inner(contract, Some(&program.interfaces)) {
            Ok(mir) => modules.push(mir),
            Err(mut errs) => diags.append(&mut errs),
        }
    }
    if diags.is_empty() {
        Ok(modules)
    } else {
        Err(diags)
    }
}

/// Runs the opt-in `E0210` zero-amount transfer lint (`--warn-zero-transfer`).
/// Returns `Severity::Warning` diagnostics; never fails compilation on its own.
pub fn check_zero_transfer_warnings(program: &Program) -> Vec<Diagnostic> {
    let mut diags = Vec::new();
    for contract in &program.contracts {
        security::check_contract_zero_transfer_warnings(contract, &mut diags);
    }
    diags
}

/// Emits `Severity::Warning` diagnostics for metadata-only constructs
/// (`upgradeable by` -> `W0201`, `@attr(...)` -> `W0202`) and EVM
/// `checkUpkeep` limitations (`automated ... when <per-record>` -> `W0203`).
/// Never fails compilation.
pub fn check_metadata_warnings(program: &Program) -> Vec<Diagnostic> {
    let mut diags = Vec::new();
    for contract in &program.contracts {
        if contract.upgradeable.is_some() {
            diags.push(Diagnostic {
                severity: Severity::Warning,
                code: "W0201",
                message: format!(
                    "'upgradeable by' on contract '{}' is recorded as metadata only; proxy upgrade codegen is not yet emitted",
                    contract.name
                ),
                span: contract.span,
            });
        }
        for attr in &contract.attributes {
            diags.push(Diagnostic {
                severity: Severity::Warning,
                code: "W0202",
                message: format!(
                    "decorator '{}' on contract '{}' is recorded as metadata only and is not applied by backends",
                    attr, contract.name
                ),
                span: contract.span,
            });
        }
        let mut non_singleton_records: HashSet<&str> = HashSet::new();
        let mut actions: Vec<&ActionDecl> = Vec::new();
        for item in &contract.items {
            match item {
                ContractItem::Entity(e) if !e.is_singleton => {
                    non_singleton_records.insert(e.name.as_str());
                }
                ContractItem::Resource(r) => {
                    non_singleton_records.insert(r.name.as_str());
                }
                ContractItem::Action(a) => actions.push(a),
                _ => {}
            }
        }
        for action in actions {
            if let Some(auto) = &action.automated {
                if let Some(cond) = &auto.condition {
                    let record_params: HashSet<&str> = action
                        .params
                        .iter()
                        .filter(|p| non_singleton_records.contains(p.ty.name.as_str()))
                        .map(|p| p.name.as_str())
                        .collect();
                    if expr_references_any_ident(cond, &record_params) {
                        diags.push(Diagnostic {
                            severity: Severity::Warning,
                            code: "W0203",
                            message: format!(
                                "automated action '{}.{}' has a 'when' condition referencing a non-singleton record parameter; EVM checkUpkeep(bytes) has no record ID and will only check the time interval (mark the entity 'singleton' to evaluate the condition in checkUpkeep)",
                                contract.name, action.name
                            ),
                            span: auto.span,
                        });
                    }
                }
            }
        }
    }
    diags
}

fn expr_references_any_ident(expr: &Expr, names: &HashSet<&str>) -> bool {
    if names.is_empty() {
        return false;
    }
    match expr {
        Expr::Ident(name, _) => names.contains(name.as_str()),
        Expr::FieldAccess { base, .. } => expr_references_any_ident(base, names),
        Expr::Index { base, index, .. } => {
            expr_references_any_ident(base, names) || expr_references_any_ident(index, names)
        }
        Expr::Binary { left, right, .. } => {
            expr_references_any_ident(left, names) || expr_references_any_ident(right, names)
        }
        Expr::Not(inner, _) | Expr::BitNot(inner, _) | Expr::Old(inner, _) => {
            expr_references_any_ident(inner, names)
        }
        Expr::ArrayLiteral { elements, .. } => {
            elements.iter().any(|e| expr_references_any_ident(e, names))
        }
        Expr::Call { args, value, .. } => {
            args.iter().any(|a| expr_references_any_ident(a, names))
                || value
                    .as_deref()
                    .is_some_and(|v| expr_references_any_ident(v, names))
        }
        Expr::DictLiteral { entries, .. } => entries
            .iter()
            .any(|(k, v)| expr_references_any_ident(k, names) || expr_references_any_ident(v, names)),
        Expr::Caller(_)
        | Expr::Owner(_)
        | Expr::Int(_, _)
        | Expr::Decimal(_, _)
        | Expr::Str(_, _)
        | Expr::Bool(_, _)
        | Expr::Hex(_, _) => false,
    }
}

pub fn check_contract(contract: &Contract) -> Result<MirModule, Vec<Diagnostic>> {
    check_contract_inner(contract, None)
}

fn check_contract_inner(
    contract: &Contract,
    interfaces: Option<&[InterfaceDecl]>,
) -> Result<MirModule, Vec<Diagnostic>> {
    let mut diags = Vec::new();
    let mut resource_names = HashSet::new();
    let mut entity_names = HashSet::new();
    let mut record_names = HashSet::new();
    let mut singleton_entity_names = HashSet::new();
    let mut event_param_counts: HashMap<String, usize> = HashMap::new();

    // Scoped metadata tables (never collide across different records)
    let mut scoped_decimals: HashMap<(String, String), u8> = HashMap::new();
    let mut record_field_types: HashMap<(String, String), TypeExpr> = HashMap::new();
    let mut dict_types: HashMap<String, (TypeExpr, TypeExpr)> = HashMap::new();
    let mut dict_fields: HashMap<(String, String), (TypeExpr, TypeExpr)> = HashMap::new();
    let mut resource_balance_decimals: HashMap<String, u8> = HashMap::new();

    let mut const_types: HashMap<String, TypeExpr> = HashMap::new();
    let mut const_int_values: HashMap<String, u64> = HashMap::new();
    let mut enum_names: HashSet<String> = HashSet::new();
    let mut enum_variants: HashMap<String, HashSet<String>> = HashMap::new();
    let mut helper_ret_types: HashMap<String, TypeExpr> = HashMap::new();

    // Validate typed integer literal bounds across the contract (E0221)
    check_contract_int_literal_ranges(contract, &mut diags);
    check_contract_old_usage(contract, &mut diags);

    // Duplicate declaration checks per namespace
    let mut seen_types: HashSet<String> = HashSet::new();
    let mut seen_consts: HashSet<String> = HashSet::new();
    let mut seen_roles: HashSet<String> = HashSet::new();
    let mut seen_events: HashSet<String> = HashSet::new();
    let mut seen_errors: HashSet<String> = HashSet::new();
    let mut seen_callables: HashSet<String> = HashSet::new();
    let mut seen_helpers: HashSet<String> = HashSet::new();

    // First pass: collect declarations, duplicates, fields, consts, roles, enums, events, helpers
    for item in &contract.items {
        match item {
            ContractItem::Const(c) => {
                if !seen_consts.insert(c.name.clone()) {
                    diags.push(Diagnostic {
                        severity: Severity::Error,
                        code: "E0217",
                        message: format!(
                            "duplicate const declaration '{}' in contract '{}'",
                            c.name, contract.name
                        ),
                        span: c.span,
                    });
                }
                security::check_expr_security(&c.value, &c.name, &mut diags);
                if let Err(msg) = lower_mir::validate_pure_clause_expr(&c.value) {
                    diags.push(Diagnostic {
                        severity: Severity::Error,
                        code: "E0224",
                        message: format!(
                            "unsupported expression in `const {}`: {msg}",
                            c.name
                        ),
                        span: c.value.span(),
                    });
                }
                const_types.insert(c.name.clone(), c.ty.clone());
                if let Expr::Int(v, _) = &c.value {
                    let (digits, _) = zork_ir::mir::split_int_suffix(v);
                    if let Ok(n) = digits.parse::<u64>() {
                        const_int_values.insert(c.name.clone(), n);
                    }
                }
            }
            ContractItem::Role(r) => {
                if !seen_roles.insert(r.name.clone()) {
                    diags.push(Diagnostic {
                        severity: Severity::Error,
                        code: "E0217",
                        message: format!(
                            "duplicate role declaration '{}' in contract '{}'",
                            r.name, contract.name
                        ),
                        span: r.span,
                    });
                }
                if let Err(msg) = lower_mir::validate_pure_clause_expr(&r.target) {
                    diags.push(Diagnostic {
                        severity: Severity::Error,
                        code: "E0224",
                        message: format!(
                            "unsupported expression in `role {}`: {msg}",
                            r.name
                        ),
                        span: r.target.span(),
                    });
                }
            }
            ContractItem::Enum(e) => {
                if !seen_types.insert(e.name.clone()) {
                    diags.push(Diagnostic {
                        severity: Severity::Error,
                        code: "E0217",
                        message: format!(
                            "duplicate type declaration '{}' in contract '{}'",
                            e.name, contract.name
                        ),
                        span: e.span,
                    });
                }
                enum_names.insert(e.name.clone());
                enum_variants.insert(
                    e.name.clone(),
                    e.variants.iter().cloned().collect(),
                );
            }
            ContractItem::Entity(e) => {
                if !seen_types.insert(e.name.clone()) {
                    diags.push(Diagnostic {
                        severity: Severity::Error,
                        code: "E0217",
                        message: format!(
                            "duplicate entity/type declaration '{}' in contract '{}'",
                            e.name, contract.name
                        ),
                        span: e.span,
                    });
                }
                entity_names.insert(e.name.clone());
                record_names.insert(e.name.clone());
                if e.is_singleton {
                    singleton_entity_names.insert(e.name.clone());
                }
                for f in &e.fields {
                    validate_dict_type(&f.ty, &mut diags);
                    record_field_types.insert((e.name.clone(), f.name.clone()), f.ty.clone());
                    if let Some(def) = &f.default {
                        security::check_expr_security(def, &e.name, &mut diags);
                    }
                    if is_dict_type(&f.ty) && f.ty.args.len() == 2 {
                        let kv = (f.ty.args[0].clone(), f.ty.args[1].clone());
                        dict_fields.insert((e.name.clone(), f.name.clone()), kv.clone());
                        dict_types.insert(f.name.clone(), kv);
                        if let Some(def) = &f.default {
                            check_dict_expr(def, Some((&f.ty.args[0], &f.ty.args[1])), &mut diags);
                        }
                    }
                    if let Some(d) = f.ty.decimals {
                        scoped_decimals.insert((e.name.clone(), f.name.clone()), d);
                    }
                }
            }
            ContractItem::Resource(r) => {
                if !seen_types.insert(r.name.clone()) {
                    diags.push(Diagnostic {
                        severity: Severity::Error,
                        code: "E0217",
                        message: format!(
                            "duplicate resource/type declaration '{}' in contract '{}'",
                            r.name, contract.name
                        ),
                        span: r.span,
                    });
                }
                resource_names.insert(r.name.clone());
                record_names.insert(r.name.clone());
                let mut res_amt_dec = None;
                for f in &r.fields {
                    validate_dict_type(&f.ty, &mut diags);
                    record_field_types.insert((r.name.clone(), f.name.clone()), f.ty.clone());
                    if let Some(def) = &f.default {
                        security::check_expr_security(def, &r.name, &mut diags);
                    }
                    if is_dict_type(&f.ty) && f.ty.args.len() == 2 {
                        let kv = (f.ty.args[0].clone(), f.ty.args[1].clone());
                        dict_fields.insert((r.name.clone(), f.name.clone()), kv.clone());
                        dict_types.insert(f.name.clone(), kv);
                        if let Some(def) = &f.default {
                            check_dict_expr(def, Some((&f.ty.args[0], &f.ty.args[1])), &mut diags);
                        }
                    }
                    if let Some(d) = f.ty.decimals {
                        scoped_decimals.insert((r.name.clone(), f.name.clone()), d);
                        if f.ty.name == "Amount" && (f.name == "amount" || f.name == "balance" || res_amt_dec.is_none()) {
                            res_amt_dec = Some(d);
                        }
                    }
                }
                if let Some(d) = res_amt_dec {
                    resource_balance_decimals.insert(r.name.clone(), d);
                }
            }
            ContractItem::Struct(s) => {
                if !seen_types.insert(s.name.clone()) {
                    diags.push(Diagnostic {
                        severity: Severity::Error,
                        code: "E0217",
                        message: format!(
                            "duplicate struct/type declaration '{}' in contract '{}'",
                            s.name, contract.name
                        ),
                        span: s.span,
                    });
                }
                record_names.insert(s.name.clone());
                for f in &s.fields {
                    validate_dict_type(&f.ty, &mut diags);
                    record_field_types.insert((s.name.clone(), f.name.clone()), f.ty.clone());
                    if let Some(def) = &f.default {
                        security::check_expr_security(def, &s.name, &mut diags);
                    }
                    if is_dict_type(&f.ty) && f.ty.args.len() == 2 {
                        let kv = (f.ty.args[0].clone(), f.ty.args[1].clone());
                        dict_fields.insert((s.name.clone(), f.name.clone()), kv.clone());
                        dict_types.insert(f.name.clone(), kv);
                        if let Some(def) = &f.default {
                            check_dict_expr(def, Some((&f.ty.args[0], &f.ty.args[1])), &mut diags);
                        }
                    }
                    if let Some(d) = f.ty.decimals {
                        scoped_decimals.insert((s.name.clone(), f.name.clone()), d);
                    }
                }
            }
            ContractItem::Event(ev) => {
                if !seen_events.insert(ev.name.clone()) {
                    diags.push(Diagnostic {
                        severity: Severity::Error,
                        code: "E0217",
                        message: format!(
                            "duplicate event declaration '{}' in contract '{}'",
                            ev.name, contract.name
                        ),
                        span: ev.span,
                    });
                }
                let indexed_count = ev.indexed.iter().filter(|&&b| b).count();
                if indexed_count > 3 {
                    diags.push(Diagnostic {
                        severity: Severity::Error,
                        code: "E0309",
                        message: format!(
                            "event '{}' has {indexed_count} indexed parameters; at most 3 are allowed",
                            ev.name
                        ),
                        span: ev.span,
                    });
                }
                event_param_counts.insert(ev.name.clone(), ev.params.len());
            }
            ContractItem::Error(err) => {
                if !seen_errors.insert(err.name.clone()) {
                    diags.push(Diagnostic {
                        severity: Severity::Error,
                        code: "E0217",
                        message: format!(
                            "duplicate error declaration '{}' in contract '{}'",
                            err.name, contract.name
                        ),
                        span: err.span,
                    });
                }
            }
            ContractItem::Helper(h) => {
                if !seen_helpers.insert(h.name.clone()) {
                    diags.push(Diagnostic {
                        severity: Severity::Error,
                        code: "E0217",
                        message: format!(
                            "duplicate helper declaration '{}' in contract '{}'",
                            h.name, contract.name
                        ),
                        span: h.span,
                    });
                }
                if let Some(rt) = &h.ret_ty {
                    helper_ret_types.insert(h.name.clone(), rt.clone());
                }
            }
            ContractItem::Action(a) => {
                if !seen_callables.insert(a.name.clone()) {
                    diags.push(Diagnostic {
                        severity: Severity::Error,
                        code: "E0217",
                        message: format!(
                            "duplicate action/view declaration '{}' in contract '{}'",
                            a.name, contract.name
                        ),
                        span: a.span,
                    });
                }
            }
            ContractItem::View(v) => {
                if !seen_callables.insert(v.name.clone()) {
                    diags.push(Diagnostic {
                        severity: Severity::Error,
                        code: "E0217",
                        message: format!(
                            "duplicate action/view declaration '{}' in contract '{}'",
                            v.name, contract.name
                        ),
                        span: v.span,
                    });
                }
            }
            ContractItem::Invariant(inv) => {
                security::check_expr_security(&inv.condition, &inv.name, &mut diags);
            }
            ContractItem::Init(_) => {}
        }
    }

    // Validate `implements` against Program.interfaces when available
    if let Some(ifaces) = interfaces {
        validate_implements(contract, ifaces, &mut diags);
    }

    // Check invariants for decimal mismatches
    let mut base_env = CheckEnv {
        fields: &dict_fields,
        fallback_fields: &dict_types,
        scoped_decimals: &scoped_decimals,
        record_field_types: &record_field_types,
        resource_balance_decimals: &resource_balance_decimals,
        const_types: &const_types,
        const_int_values: &const_int_values,
        enum_names: &enum_names,
        enum_variants: &enum_variants,
        record_names: &record_names,
        helper_ret_types: &helper_ret_types,
        locals: HashMap::new(),
        record_vars: HashMap::new(),
        scalar_locals: HashMap::new(),
        local_type_exprs: HashMap::new(),
        var_decimals: HashMap::new(),
        mut_locals: HashSet::new(),
        immut_locals: HashSet::new(),
    };
    for name in entity_names.iter().chain(resource_names.iter()) {
        base_env.record_vars.insert(name.clone(), name.clone());
        base_env.local_type_exprs.insert(
            name.clone(),
            TypeExpr {
                name: name.clone(),
                args: vec![],
                decimals: None,
                span: contract.span,
            },
        );
    }
    for item in &contract.items {
        if let ContractItem::Invariant(inv) = item {
            check_expr_decimals(&inv.condition, &base_env, &inv.name, &mut diags);
        }
    }

    let privileged_helpers = security::compute_privileged_helpers(contract);
    let helper_names: HashSet<String> = contract
        .items
        .iter()
        .filter_map(|item| match item {
            ContractItem::Helper(h) => Some(h.name.clone()),
            _ => None,
        })
        .collect();
    let pure_helpers = compute_pure_helpers(contract, &helper_names);
    check_helper_calls_in_contract(contract, &helper_names, &mut diags);

    // Second pass: check helpers, init, actions, views recursively
    for item in &contract.items {
        match item {
            ContractItem::Helper(helper) => {
                security::check_helper_security(helper, &mut diags);
                let mut helper_env = base_env.clone();
                let mut mut_params = HashSet::new();
                let mut immut_params = HashSet::new();
                for p in &helper.params {
                    bind_param_env(
                        p,
                        &mut helper_env,
                        &mut mut_params,
                        &mut immut_params,
                        &mut diags,
                    );
                }
                let mut saw_interaction = false;
                let mut destroyed = HashSet::new();
                check_stmts_recursive(
                    &helper.body,
                    &helper.name,
                    StmtMode::Helper,
                    &mut helper_env,
                    &mut_params,
                    &immut_params,
                    &mut saw_interaction,
                    &mut destroyed,
                    &pure_helpers,
                    &mut diags,
                );
            }
            ContractItem::Init(init_decl) => {
                security::check_init_security(init_decl, &mut diags);
                check_duplicate_singleton_params(
                    "init",
                    &init_decl.params,
                    &singleton_entity_names,
                    &mut diags,
                );
                let mut init_env = base_env.clone();
                let mut mut_params = HashSet::new();
                let mut immut_params = HashSet::new();
                for p in &init_decl.params {
                    bind_param_env(
                        p,
                        &mut init_env,
                        &mut mut_params,
                        &mut immut_params,
                        &mut diags,
                    );
                }
                for req in &init_decl.requires {
                    check_expr_dict_indexes(&req.condition, &init_env, &mut diags);
                    check_expr_decimals(&req.condition, &init_env, "init", &mut diags);
                }
                let mut saw_interaction = false;
                let mut destroyed = HashSet::new();
                check_stmts_recursive(
                    &init_decl.body,
                    "init",
                    StmtMode::Init,
                    &mut init_env,
                    &mut_params,
                    &immut_params,
                    &mut saw_interaction,
                    &mut destroyed,
                    &pure_helpers,
                    &mut diags,
                );
            }
            ContractItem::Action(action) => {
                security::check_action_security_with_helpers(
                    action,
                    &privileged_helpers,
                    &mut diags,
                );
                check_duplicate_singleton_params(
                    &action.name,
                    &action.params,
                    &singleton_entity_names,
                    &mut diags,
                );
                // Rule 1: Mandatory `by` authorization clause
                match &action.by {
                    Some(AuthClause::Caller | AuthClause::Anyone | AuthClause::Owner) => {}
                    Some(AuthClause::Expr(e)) => {
                        if let Err(msg) = lower_mir::validate_pure_clause_expr(e) {
                            diags.push(Diagnostic {
                                severity: Severity::Error,
                                code: "E0224",
                                message: format!(
                                    "unsupported expression in `by` clause of action '{}': {msg}",
                                    action.name
                                ),
                                span: e.span(),
                            });
                        }
                    }
                    None => {
                        diags.push(Diagnostic {
                            severity: Severity::Error,
                            code: "E0201",
                            message: format!(
                                "action '{}' must declare an explicit `by` clause (e.g., `by caller`, `by anyone`, `by vault.owner`)",
                                action.name
                            ),
                            span: action.span,
                        });
                    }
                }

                let mut act_env = base_env.clone();
                let mut mut_params = HashSet::new();
                let mut immut_params = HashSet::new();
                for p in &action.params {
                    bind_param_env(
                        p,
                        &mut act_env,
                        &mut mut_params,
                        &mut immut_params,
                        &mut diags,
                    );
                }

                for req in &action.requires {
                    check_expr_dict_indexes(&req.condition, &act_env, &mut diags);
                    check_expr_decimals(&req.condition, &act_env, &action.name, &mut diags);
                }
                if let Some(auto) = &action.automated {
                    if let Err(msg) = lower_mir::validate_pure_clause_expr(&auto.interval) {
                        diags.push(Diagnostic {
                            severity: Severity::Error,
                            code: "E0224",
                            message: format!(
                                "unsupported expression in `automated every` clause of action '{}': {msg}",
                                action.name
                            ),
                            span: auto.interval.span(),
                        });
                    }
                    check_expr_dict_indexes(&auto.interval, &act_env, &mut diags);
                    check_expr_decimals(&auto.interval, &act_env, &action.name, &mut diags);
                    if let Some(cond) = &auto.condition {
                        if let Err(msg) = lower_mir::validate_pure_clause_expr(cond) {
                            diags.push(Diagnostic {
                                severity: Severity::Error,
                                code: "E0224",
                                message: format!(
                                    "unsupported expression in `automated when` clause of action '{}': {msg}",
                                    action.name
                                ),
                                span: cond.span(),
                            });
                        }
                        check_expr_dict_indexes(cond, &act_env, &mut diags);
                        check_expr_decimals(cond, &act_env, &action.name, &mut diags);
                    }
                }

                let mut saw_interaction = false;
                let mut destroyed = HashSet::new();
                check_stmts_recursive(
                    &action.body,
                    &action.name,
                    StmtMode::Action,
                    &mut act_env,
                    &mut_params,
                    &immut_params,
                    &mut saw_interaction,
                    &mut destroyed,
                    &pure_helpers,
                    &mut diags,
                );

                for ens in &action.ensures {
                    check_expr_dict_indexes(ens, &act_env, &mut diags);
                    check_expr_decimals(ens, &act_env, &action.name, &mut diags);
                }
                for em in &action.emits {
                    match event_param_counts.get(&em.event_name) {
                        Some(&expected_arity) => {
                            if em.args.len() != expected_arity {
                                diags.push(Diagnostic {
                                    severity: Severity::Error,
                                    code: "E0218",
                                    message: format!(
                                        "event '{}' in action '{}' expects {} argument(s), found {}",
                                        em.event_name,
                                        action.name,
                                        expected_arity,
                                        em.args.len()
                                    ),
                                    span: em.span,
                                });
                            }
                        }
                        None => {
                            diags.push(Diagnostic {
                                severity: Severity::Error,
                                code: "E0218",
                                message: format!(
                                    "action '{}' emits undeclared event '{}'",
                                    action.name, em.event_name
                                ),
                                span: em.span,
                            });
                        }
                    }
                    for arg in &em.args {
                        check_expr_dict_indexes(arg, &act_env, &mut diags);
                        check_expr_decimals(arg, &act_env, &action.name, &mut diags);
                    }
                }
            }
            ContractItem::View(view) => {
                security::check_view_security(view, &mut diags);
                check_duplicate_singleton_params(
                    &view.name,
                    &view.params,
                    &singleton_entity_names,
                    &mut diags,
                );
                let mut view_env = base_env.clone();
                let mut mut_params = HashSet::new();
                let mut immut_params = HashSet::new();
                for p in &view.params {
                    bind_param_env(
                        p,
                        &mut view_env,
                        &mut mut_params,
                        &mut immut_params,
                        &mut diags,
                    );
                }
                let mut saw_interaction = false;
                let mut destroyed = HashSet::new();
                check_stmts_recursive(
                    &view.body,
                    &view.name,
                    StmtMode::View,
                    &mut view_env,
                    &mut_params,
                    &immut_params,
                    &mut saw_interaction,
                    &mut destroyed,
                    &pure_helpers,
                    &mut diags,
                );
            }
            _ => {}
        }
    }

    if !diags.is_empty() {
        return Err(diags);
    }

    Ok(lower_mir::lower_contract_to_mir(contract))
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum StmtMode {
    Action,
    Init,
    Helper,
    View,
}

#[derive(Clone)]
struct CheckEnv<'a> {
    fields: &'a HashMap<(String, String), (TypeExpr, TypeExpr)>,
    fallback_fields: &'a HashMap<String, (TypeExpr, TypeExpr)>,
    scoped_decimals: &'a HashMap<(String, String), u8>,
    record_field_types: &'a HashMap<(String, String), TypeExpr>,
    resource_balance_decimals: &'a HashMap<String, u8>,
    const_types: &'a HashMap<String, TypeExpr>,
    const_int_values: &'a HashMap<String, u64>,
    enum_names: &'a HashSet<String>,
    enum_variants: &'a HashMap<String, HashSet<String>>,
    record_names: &'a HashSet<String>,
    helper_ret_types: &'a HashMap<String, TypeExpr>,
    locals: HashMap<String, (TypeExpr, TypeExpr)>,
    record_vars: HashMap<String, String>,
    scalar_locals: HashMap<String, String>,
    local_type_exprs: HashMap<String, TypeExpr>,
    var_decimals: HashMap<String, u8>,
    mut_locals: HashSet<String>,
    immut_locals: HashSet<String>,
}

fn check_duplicate_singleton_params(
    fn_name: &str,
    params: &[Param],
    singleton_entities: &HashSet<String>,
    diags: &mut Vec<Diagnostic>,
) {
    let mut seen: HashMap<String, String> = HashMap::new();
    for p in params {
        if singleton_entities.contains(&p.ty.name) {
            if let Some(prev) = seen.insert(p.ty.name.clone(), p.name.clone()) {
                diags.push(Diagnostic {
                    severity: Severity::Error,
                    code: "E0220",
                    message: format!(
                        "function '{}' cannot take multiple parameters ('{}' and '{}') of singleton entity '{}'",
                        fn_name, prev, p.name, p.ty.name
                    ),
                    span: p.span,
                });
            }
        }
    }
}

fn bind_param_env(
    p: &Param,
    env: &mut CheckEnv<'_>,
    mut_params: &mut HashSet<String>,
    immut_params: &mut HashSet<String>,
    diags: &mut Vec<Diagnostic>,
) {
    validate_dict_type(&p.ty, diags);
    env.local_type_exprs.insert(p.name.clone(), p.ty.clone());
    if is_dict_type(&p.ty) && p.ty.args.len() == 2 {
        env.locals.insert(p.name.clone(), (p.ty.args[0].clone(), p.ty.args[1].clone()));
    } else {
        if env.record_names.contains(&p.ty.name) {
            env.record_vars.insert(p.name.clone(), p.ty.name.clone());
        }
        env.scalar_locals.insert(p.name.clone(), p.ty.name.clone());
    }
    if p.is_mut {
        mut_params.insert(p.name.clone());
    } else {
        immut_params.insert(p.name.clone());
    }
    if let Some(d) = p.ty.decimals {
        env.var_decimals.insert(p.name.clone(), d);
    }
}

#[allow(clippy::too_many_arguments)]
fn check_stmts_recursive(
    stmts: &[Stmt],
    fn_name: &str,
    mode: StmtMode,
    env: &mut CheckEnv<'_>,
    mut_params: &HashSet<String>,
    immut_params: &HashSet<String>,
    saw_interaction: &mut bool,
    destroyed: &mut HashSet<String>,
    pure_helpers: &HashSet<String>,
    diags: &mut Vec<Diagnostic>,
) {
    for stmt in stmts {
        match stmt {
            Stmt::Match { subject, arms, .. } => {
                if mode == StmtMode::View {
                    check_no_calls_in_view_expr(subject, fn_name, pure_helpers, diags);
                }
                check_dict_expr(subject, None, diags);
                check_expr_dict_indexes(subject, env, diags);
                check_expr_decimals(subject, env, fn_name, diags);
                for arm in arms {
                    if let MatchPattern::Variant { enum_name, variant, span } = &arm.pattern {
                        if !env.enum_names.contains(enum_name) {
                            diags.push(Diagnostic {
                                severity: Severity::Error,
                                code: "E0215",
                                message: format!(
                                    "unknown enum '{}' in match pattern of '{}'",
                                    enum_name, fn_name
                                ),
                                span: *span,
                            });
                        } else if !env
                            .enum_variants
                            .get(enum_name)
                            .is_some_and(|vs| vs.contains(variant))
                        {
                            diags.push(Diagnostic {
                                severity: Severity::Error,
                                code: "E0215",
                                message: format!(
                                    "unknown variant '{}' of enum '{}' in match pattern of '{}'",
                                    variant, enum_name, fn_name
                                ),
                                span: *span,
                            });
                        }
                    }
                    let mut arm_env = env.clone();
                    let mut arm_saw = *saw_interaction;
                    let mut arm_destroyed = destroyed.clone();
                    check_stmts_recursive(
                        &arm.body,
                        fn_name,
                        mode,
                        &mut arm_env,
                        mut_params,
                        immut_params,
                        &mut arm_saw,
                        &mut arm_destroyed,
                        pure_helpers,
                        diags,
                    );
                    *saw_interaction = *saw_interaction || arm_saw;
                    destroyed.extend(arm_destroyed);
                }
            }
            Stmt::Let { name, is_mut, value, .. } => {
                if mode == StmtMode::View {
                    check_no_calls_in_view_expr(value, fn_name, pure_helpers, diags);
                }
                check_dict_expr(value, None, diags);
                check_expr_dict_indexes(value, env, diags);
                check_expr_decimals(value, env, fn_name, diags);
                if *is_mut {
                    env.mut_locals.insert(name.clone());
                    env.immut_locals.remove(name);
                } else {
                    env.mut_locals.remove(name);
                    env.immut_locals.insert(name.clone());
                }
                if let Some(ty_expr) = infer_dict_type_expr(value, env) {
                    if is_dict_type(&ty_expr) && ty_expr.args.len() == 2 {
                        env.locals.insert(name.clone(), (ty_expr.args[0].clone(), ty_expr.args[1].clone()));
                        env.local_type_exprs.insert(name.clone(), ty_expr);
                        env.record_vars.remove(name);
                    }
                } else if let Some(te) = infer_full_type_expr(value, env) {
                    if let Some(d) = te.decimals {
                        env.var_decimals.insert(name.clone(), d);
                    }
                    if env.record_names.contains(&te.name) {
                        env.record_vars.insert(name.clone(), te.name.clone());
                    } else {
                        env.record_vars.remove(name);
                    }
                    env.scalar_locals.insert(name.clone(), te.name.clone());
                    env.local_type_exprs.insert(name.clone(), te);
                } else if let Some(st) = infer_expr_type_env(value, env) {
                    env.record_vars.remove(name);
                    env.scalar_locals.insert(name.clone(), st.clone());
                    env.local_type_exprs.insert(
                        name.clone(),
                        TypeExpr {
                            name: st,
                            args: vec![],
                            decimals: expr_decimals(value, env),
                            span: value.span(),
                        },
                    );
                } else {
                    env.record_vars.remove(name);
                }
                if let Some(d) = expr_decimals(value, env) {
                    env.var_decimals.insert(name.clone(), d);
                }
            }
            Stmt::Assign { target, value, span } => {
                if mode == StmtMode::View {
                    diags.push(Diagnostic {
                        severity: Severity::Error,
                        code: "E0206",
                        message: format!(
                            "view '{}' must be pure and cannot mutate state or call externally",
                            fn_name
                        ),
                        span: *span,
                    });
                    continue;
                }
                if !matches!(
                    target,
                    Expr::Ident(..) | Expr::FieldAccess { .. } | Expr::Index { .. }
                ) {
                    diags.push(Diagnostic {
                        severity: Severity::Error,
                        code: "E0205",
                        message: format!(
                            "invalid assignment target in {} '{}': expected variable, field, or index expression",
                            match mode {
                                StmtMode::Init => "init",
                                StmtMode::Helper => "helper",
                                _ => "action",
                            },
                            fn_name
                        ),
                        span: target.span(),
                    });
                    continue;
                }
                if let Some(bname) = root_ident(target) {
                    let is_indexed_or_field = matches!(target, Expr::FieldAccess { .. } | Expr::Index { .. });
                    if !is_indexed_or_field
                        && env.immut_locals.contains(bname)
                        && !env.mut_locals.contains(bname)
                    {
                        diags.push(Diagnostic {
                            severity: Severity::Error,
                            code: "E0205",
                            message: format!(
                                "cannot reassign immutable local '{}' in {} '{}' without `mut`",
                                bname,
                                match mode {
                                    StmtMode::Init => "init",
                                    StmtMode::Helper => "helper",
                                    _ => "action",
                                },
                                fn_name
                            ),
                            span: *span,
                        });
                    } else if (is_indexed_or_field || !env.mut_locals.contains(bname))
                        && immut_params.contains(bname)
                        && !mut_params.contains(bname)
                    {
                        diags.push(Diagnostic {
                            severity: Severity::Error,
                            code: "E0205",
                            message: format!(
                                "cannot mutate parameter '{}' in {} '{}' without `mut`",
                                bname,
                                match mode {
                                    StmtMode::Init => "init",
                                    StmtMode::Helper => "helper",
                                    _ => "action",
                                },
                                fn_name
                            ),
                            span: *span,
                        });
                    }
                }
                check_expr_dict_indexes(target, env, diags);
                check_expr_dict_indexes(value, env, diags);
                check_expr_decimals(target, env, fn_name, diags);
                check_expr_decimals(value, env, fn_name, diags);
                if let Expr::Index { base, index, .. } = target {
                    if let Some((_, vt)) = check_dict_index(base, index, env, diags) {
                        if let Some(val_ty) = infer_expr_type_env(value, env) {
                            if !types_compatible(&vt.name, &val_ty) {
                                diags.push(Diagnostic {
                                    severity: Severity::Error,
                                    code: "E0215",
                                    message: format!(
                                        "dictionary value type mismatch in '{}': expected '{}', found '{}'",
                                        fn_name, vt.name, val_ty
                                    ),
                                    span: value.span(),
                                });
                            }
                        }
                    }
                } else if let Some((kt, vt)) = lookup_dict_type(target, env) {
                    check_dict_expr(value, Some((&kt, &vt)), diags);
                } else {
                    check_dict_expr(value, None, diags);
                }
                if mode == StmtMode::Action && *saw_interaction {
                    diags.push(Diagnostic {
                        severity: Severity::Error,
                        code: "E0202",
                        message: format!(
                            "CEI/reentrancy violation in action '{}': state mutation after external interaction",
                            fn_name
                        ),
                        span: *span,
                    });
                }
                if let (Some(td), Some(vd)) = (expr_decimals(target, env), expr_decimals(value, env)) {
                    if td != vd {
                        diags.push(Diagnostic {
                            severity: Severity::Error,
                            code: "E0204",
                            message: format!(
                                "unit mismatch in '{}': cannot assign Amount(decimals: {}) to Amount(decimals: {})",
                                fn_name, vd, td
                            ),
                            span: *span,
                        });
                    }
                }
            }
            Stmt::Transfer { amount, from, to, span } => {
                if mode == StmtMode::View {
                    diags.push(Diagnostic {
                        severity: Severity::Error,
                        code: "E0206",
                        message: format!(
                            "view '{}' must be pure and cannot mutate state or call externally",
                            fn_name
                        ),
                        span: *span,
                    });
                    continue;
                }
                check_expr_dict_indexes(amount, env, diags);
                check_expr_decimals(amount, env, fn_name, diags);
                check_resource_decimals(amount, Some(from), Some(to), env, fn_name, *span, diags);
                *saw_interaction = true;
            }
            Stmt::Mint { amount, to, span } => {
                if mode == StmtMode::View {
                    diags.push(Diagnostic {
                        severity: Severity::Error,
                        code: "E0206",
                        message: format!(
                            "view '{}' must be pure and cannot mutate state or call externally",
                            fn_name
                        ),
                        span: *span,
                    });
                    continue;
                }
                check_expr_dict_indexes(amount, env, diags);
                check_expr_decimals(amount, env, fn_name, diags);
                check_resource_decimals(amount, None, Some(to), env, fn_name, *span, diags);
                if mode == StmtMode::Action && *saw_interaction {
                    diags.push(Diagnostic {
                        severity: Severity::Error,
                        code: "E0202",
                        message: format!("CEI violation in '{}': mint after external interaction", fn_name),
                        span: *span,
                    });
                }
            }
            Stmt::Burn { amount, from, span } => {
                if mode == StmtMode::View {
                    diags.push(Diagnostic {
                        severity: Severity::Error,
                        code: "E0206",
                        message: format!(
                            "view '{}' must be pure and cannot mutate state or call externally",
                            fn_name
                        ),
                        span: *span,
                    });
                    continue;
                }
                check_expr_dict_indexes(amount, env, diags);
                check_expr_decimals(amount, env, fn_name, diags);
                check_resource_decimals(amount, Some(from), None, env, fn_name, *span, diags);
                if mode == StmtMode::Action && *saw_interaction {
                    diags.push(Diagnostic {
                        severity: Severity::Error,
                        code: "E0202",
                        message: format!("CEI violation in '{}': burn after external interaction", fn_name),
                        span: *span,
                    });
                }
            }
            Stmt::Create { fields, span, .. } => {
                if mode == StmtMode::View {
                    diags.push(Diagnostic {
                        severity: Severity::Error,
                        code: "E0206",
                        message: format!(
                            "view '{}' must be pure and cannot mutate state or call externally",
                            fn_name
                        ),
                        span: *span,
                    });
                    continue;
                }
                for (_, val) in fields {
                    check_expr_dict_indexes(val, env, diags);
                    check_expr_decimals(val, env, fn_name, diags);
                }
            }
            Stmt::Destroy { target, span } => {
                if mode == StmtMode::View {
                    diags.push(Diagnostic {
                        severity: Severity::Error,
                        code: "E0206",
                        message: format!(
                            "view '{}' must be pure and cannot mutate state or call externally",
                            fn_name
                        ),
                        span: *span,
                    });
                    continue;
                }
                if mode == StmtMode::Action && *saw_interaction {
                    diags.push(Diagnostic {
                        severity: Severity::Error,
                        code: "E0202",
                        message: format!("CEI violation in '{}': destroy after external interaction", fn_name),
                        span: *span,
                    });
                }
                let name = fmt_expr(target);
                if !destroyed.insert(name.clone()) {
                    diags.push(Diagnostic {
                        severity: Severity::Error,
                        code: "E0203",
                        message: format!("linear resource '{}' destroyed more than once", name),
                        span: *span,
                    });
                }
            }
            Stmt::Call { args, value, span, .. } => {
                if mode == StmtMode::View {
                    diags.push(Diagnostic {
                        severity: Severity::Error,
                        code: "E0206",
                        message: format!(
                            "view '{}' must be pure and cannot mutate state or call externally",
                            fn_name
                        ),
                        span: *span,
                    });
                    continue;
                }
                for arg in args {
                    check_expr_dict_indexes(arg, env, diags);
                    check_expr_decimals(arg, env, fn_name, diags);
                }
                if let Some(ev) = value {
                    check_expr_dict_indexes(ev, env, diags);
                    check_expr_decimals(ev, env, fn_name, diags);
                }
                *saw_interaction = true;
            }
            Stmt::Fail { reason, .. } => {
                if mode == StmtMode::View {
                    check_no_calls_in_view_expr(reason, fn_name, pure_helpers, diags);
                }
                check_expr_dict_indexes(reason, env, diags);
                check_expr_decimals(reason, env, fn_name, diags);
            }
            Stmt::Return { value: Some(v), .. } => {
                if mode == StmtMode::View {
                    check_no_calls_in_view_expr(v, fn_name, pure_helpers, diags);
                }
                check_dict_expr(v, None, diags);
                check_expr_dict_indexes(v, env, diags);
                check_expr_decimals(v, env, fn_name, diags);
            }
            Stmt::Return { value: None, .. } => {}
            Stmt::Expr { expr, .. } => {
                if mode == StmtMode::View {
                    check_no_calls_in_view_expr(expr, fn_name, pure_helpers, diags);
                }
                check_dict_expr(expr, None, diags);
                check_expr_dict_indexes(expr, env, diags);
                check_expr_decimals(expr, env, fn_name, diags);
            }
            Stmt::If { cond, then_body, else_body, .. } => {
                if mode == StmtMode::View {
                    check_no_calls_in_view_expr(cond, fn_name, pure_helpers, diags);
                }
                check_expr_dict_indexes(cond, env, diags);
                check_expr_decimals(cond, env, fn_name, diags);

                // Branch-join semantics for CEI (E0202) and double-destroy (E0203)
                let saw_before = *saw_interaction;
                let destroyed_before = destroyed.clone();

                let mut then_env = env.clone();
                let mut saw_then = saw_before;
                let mut destroyed_then = destroyed_before.clone();
                check_stmts_recursive(
                    then_body,
                    fn_name,
                    mode,
                    &mut then_env,
                    mut_params,
                    immut_params,
                    &mut saw_then,
                    &mut destroyed_then,
                    pure_helpers,
                    diags,
                );

                let mut else_env = env.clone();
                let mut saw_else = saw_before;
                let mut destroyed_else = destroyed_before;
                check_stmts_recursive(
                    else_body,
                    fn_name,
                    mode,
                    &mut else_env,
                    mut_params,
                    immut_params,
                    &mut saw_else,
                    &mut destroyed_else,
                    pure_helpers,
                    diags,
                );

                *saw_interaction = saw_then || saw_else;
                *destroyed = destroyed_then.union(&destroyed_else).cloned().collect();
            }
            Stmt::For { var, iter, body, span } => {
                if mode == StmtMode::View {
                    check_no_calls_in_view_expr(iter, fn_name, pure_helpers, diags);
                }
                check_expr_dict_indexes(iter, env, diags);
                check_expr_decimals(iter, env, fn_name, diags);

                let loop_elem_ty = validate_bounded_for_iter(iter, env);
                if loop_elem_ty.is_none() {
                    diags.push(Diagnostic {
                        severity: Severity::Error,
                        code: "E0216",
                        message: format!(
                            "unsupported 'for' loop iterator in '{}': only fixed-length Array<T, N> (N <= 64) or bounded integer constant (<= 64) is supported",
                            fn_name
                        ),
                        span: *span,
                    });
                }

                let mut loop_env = env.clone();
                loop_env.mut_locals.remove(var);
                loop_env.immut_locals.insert(var.clone());
                if let Some(elem_te) = loop_elem_ty {
                    if let Some(d) = elem_te.decimals {
                        loop_env.var_decimals.insert(var.clone(), d);
                    }
                    if loop_env.record_names.contains(&elem_te.name) {
                        loop_env.record_vars.insert(var.clone(), elem_te.name.clone());
                    } else {
                        loop_env.record_vars.remove(var);
                    }
                    loop_env.scalar_locals.insert(var.clone(), elem_te.name.clone());
                    loop_env.local_type_exprs.insert(var.clone(), elem_te);
                }

                check_stmts_recursive(
                    body,
                    fn_name,
                    mode,
                    &mut loop_env,
                    mut_params,
                    immut_params,
                    saw_interaction,
                    destroyed,
                    pure_helpers,
                    diags,
                );
            }
        }
    }
}

fn validate_bounded_for_iter(iter: &Expr, env: &CheckEnv<'_>) -> Option<TypeExpr> {
    if let Expr::Int(v, span) = iter {
        let (digits, _) = zork_ir::mir::split_int_suffix(v);
        if let Ok(n) = digits.parse::<u64>() {
            if n <= 64 {
                return Some(TypeExpr {
                    name: "u64".to_string(),
                    args: vec![],
                    decimals: None,
                    span: *span,
                });
            }
        }
        return None;
    }
    if let Expr::Ident(name, span) = iter {
        if let Some(&n) = env.const_int_values.get(name) {
            if n <= 64 {
                return Some(TypeExpr {
                    name: "u64".to_string(),
                    args: vec![],
                    decimals: None,
                    span: *span,
                });
            }
        }
    }
    if let Some(te) = infer_full_type_expr(iter, env) {
        if te.name == "Array" && te.args.len() >= 2 {
            if let Ok(n) = te.args[1].name.parse::<u64>() {
                if n <= 64 {
                    return Some(te.args[0].clone());
                }
            }
        }
    }
    None
}

fn root_ident(expr: &Expr) -> Option<&str> {
    match expr {
        Expr::Ident(n, _) => Some(n.as_str()),
        Expr::FieldAccess { base, .. } | Expr::Index { base, .. } => root_ident(base),
        _ => None,
    }
}

fn check_resource_decimals(
    amount: &Expr,
    from: Option<&Expr>,
    to: Option<&Expr>,
    env: &CheckEnv<'_>,
    fn_name: &str,
    span: zork_diagnostics::Span,
    diags: &mut Vec<Diagnostic>,
) {
    let amt_dec = expr_decimals(amount, env);
    let from_dec = from.and_then(|e| resource_target_decimals(e, env));
    let to_dec = to.and_then(|e| resource_target_decimals(e, env));
    if let (Some(fd), Some(td)) = (from_dec, to_dec) {
        if fd != td {
            diags.push(Diagnostic {
                severity: Severity::Error,
                code: "E0204",
                message: format!(
                    "unit mismatch in '{}': cannot transfer between resources with decimals {} and {}",
                    fn_name, fd, td
                ),
                span,
            });
            return;
        }
    }
    if let Some(ad) = amt_dec {
        for target_dec in [from_dec, to_dec].into_iter().flatten() {
            if ad != target_dec {
                diags.push(Diagnostic {
                    severity: Severity::Error,
                    code: "E0204",
                    message: format!(
                        "unit mismatch in '{}': amount has decimals {} but resource expects decimals {}",
                        fn_name, ad, target_dec
                    ),
                    span,
                });
                return;
            }
        }
    }
}

fn resource_target_decimals(expr: &Expr, env: &CheckEnv<'_>) -> Option<u8> {
    match expr {
        Expr::Ident(name, _) => {
            let rec_ty = env.record_vars.get(name)?;
            env.resource_balance_decimals.get(rec_ty).copied()
        }
        Expr::FieldAccess { .. } | Expr::Index { .. } => expr_decimals(expr, env),
        _ => None,
    }
}

fn type_exprs_compatible(expected: &TypeExpr, actual: &TypeExpr) -> bool {
    if !types_compatible(&expected.name, &actual.name) {
        return false;
    }
    if expected.decimals != actual.decimals {
        return false;
    }
    if expected.args.len() != actual.args.len() {
        return false;
    }
    expected
        .args
        .iter()
        .zip(actual.args.iter())
        .all(|(e, a)| type_exprs_compatible(e, a))
}

fn validate_implements(
    contract: &Contract,
    interfaces: &[InterfaceDecl],
    diags: &mut Vec<Diagnostic>,
) {
    for iface_name in &contract.implements {
        let Some(iface) = interfaces.iter().find(|i| &i.name == iface_name) else {
            diags.push(Diagnostic {
                severity: Severity::Error,
                code: "E0219",
                message: format!(
                    "contract '{}' implements undeclared interface '{}'",
                    contract.name, iface_name
                ),
                span: contract.span,
            });
            continue;
        };
        for method in &iface.methods {
            if method.is_view {
                let found = contract.items.iter().find_map(|item| match item {
                    ContractItem::View(v) if v.name == method.name => Some(v),
                    _ => None,
                });
                let Some(view) = found else {
                    diags.push(Diagnostic {
                        severity: Severity::Error,
                        code: "E0219",
                        message: format!(
                            "contract '{}' missing view '{}' required by interface '{}'",
                            contract.name, method.name, iface.name
                        ),
                        span: contract.span,
                    });
                    continue;
                };
                if view.params.len() != method.params.len() {
                    diags.push(Diagnostic {
                        severity: Severity::Error,
                        code: "E0219",
                        message: format!(
                            "view '{}' in contract '{}' has {} parameter(s), but interface '{}' expects {}",
                            view.name,
                            contract.name,
                            view.params.len(),
                            iface.name,
                            method.params.len()
                        ),
                        span: view.span,
                    });
                } else {
                    for (idx, (exp_p, act_p)) in method.params.iter().zip(view.params.iter()).enumerate() {
                        if !type_exprs_compatible(&exp_p.ty, &act_p.ty) {
                            diags.push(Diagnostic {
                                severity: Severity::Error,
                                code: "E0219",
                                message: format!(
                                    "view '{}' parameter {} ('{}') in contract '{}' has type '{}', but interface '{}' expects '{}'",
                                    view.name,
                                    idx + 1,
                                    act_p.name,
                                    contract.name,
                                    fmt_type_expr(&act_p.ty),
                                    iface.name,
                                    fmt_type_expr(&exp_p.ty)
                                ),
                                span: act_p.span,
                            });
                        }
                    }
                }
                if let Some(exp_ret) = &method.ret_ty {
                    if !type_exprs_compatible(exp_ret, &view.ret_ty) {
                        diags.push(Diagnostic {
                            severity: Severity::Error,
                            code: "E0219",
                            message: format!(
                                "view '{}' in contract '{}' returns '{}', but interface '{}' expects '{}'",
                                view.name,
                                contract.name,
                                fmt_type_expr(&view.ret_ty),
                                iface.name,
                                fmt_type_expr(exp_ret)
                            ),
                            span: view.span,
                        });
                    }
                }
            } else {
                let found = contract.items.iter().find_map(|item| match item {
                    ContractItem::Action(a) if a.name == method.name => Some(a),
                    _ => None,
                });
                let Some(action) = found else {
                    diags.push(Diagnostic {
                        severity: Severity::Error,
                        code: "E0219",
                        message: format!(
                            "contract '{}' missing action '{}' required by interface '{}'",
                            contract.name, method.name, iface.name
                        ),
                        span: contract.span,
                    });
                    continue;
                };
                if action.params.len() != method.params.len() {
                    diags.push(Diagnostic {
                        severity: Severity::Error,
                        code: "E0219",
                        message: format!(
                            "action '{}' in contract '{}' has {} parameter(s), but interface '{}' expects {}",
                            action.name,
                            contract.name,
                            action.params.len(),
                            iface.name,
                            method.params.len()
                        ),
                        span: action.span,
                    });
                } else {
                    for (idx, (exp_p, act_p)) in method.params.iter().zip(action.params.iter()).enumerate() {
                        if !type_exprs_compatible(&exp_p.ty, &act_p.ty) {
                            diags.push(Diagnostic {
                                severity: Severity::Error,
                                code: "E0219",
                                message: format!(
                                    "action '{}' parameter {} ('{}') in contract '{}' has type '{}', but interface '{}' expects '{}'",
                                    action.name,
                                    idx + 1,
                                    act_p.name,
                                    contract.name,
                                    fmt_type_expr(&act_p.ty),
                                    iface.name,
                                    fmt_type_expr(&exp_p.ty)
                                ),
                                span: act_p.span,
                            });
                        }
                    }
                }
                match (&method.ret_ty, &action.ret_ty) {
                    (Some(exp_ret), Some(act_ret)) => {
                        if !type_exprs_compatible(exp_ret, act_ret) {
                            diags.push(Diagnostic {
                                severity: Severity::Error,
                                code: "E0219",
                                message: format!(
                                    "action '{}' in contract '{}' returns '{}', but interface '{}' expects '{}'",
                                    action.name,
                                    contract.name,
                                    fmt_type_expr(act_ret),
                                    iface.name,
                                    fmt_type_expr(exp_ret)
                                ),
                                span: action.span,
                            });
                        }
                    }
                    (Some(exp_ret), None) => {
                        diags.push(Diagnostic {
                            severity: Severity::Error,
                            code: "E0219",
                            message: format!(
                                "action '{}' in contract '{}' has no return type, but interface '{}' expects '{}'",
                                action.name,
                                contract.name,
                                iface.name,
                                fmt_type_expr(exp_ret)
                            ),
                            span: action.span,
                        });
                    }
                    (None, Some(act_ret)) => {
                        diags.push(Diagnostic {
                            severity: Severity::Error,
                            code: "E0219",
                            message: format!(
                                "action '{}' in contract '{}' returns '{}', but interface '{}' expects no return value",
                                action.name,
                                contract.name,
                                fmt_type_expr(act_ret),
                                iface.name
                            ),
                            span: action.span,
                        });
                    }
                    (None, None) => {}
                }
            }
        }
    }
}

fn infer_full_type_expr(expr: &Expr, env: &CheckEnv<'_>) -> Option<TypeExpr> {
    match expr {
        Expr::Ident(n, _) => env
            .local_type_exprs
            .get(n)
            .cloned()
            .or_else(|| env.const_types.get(n).cloned()),
        Expr::FieldAccess { base, field, span } => {
            if let Expr::Ident(ename, _) = base.as_ref() {
                if env.enum_names.contains(ename) && !env.local_type_exprs.contains_key(ename) {
                    return Some(TypeExpr {
                        name: ename.clone(),
                        args: vec![],
                        decimals: None,
                        span: *span,
                    });
                }
            }
            let base_ty = infer_full_type_expr(base, env)?;
            env.record_field_types.get(&(base_ty.name, field.clone())).cloned()
        }
        Expr::Index { base, .. } => {
            let base_ty = infer_full_type_expr(base, env)?;
            if is_dict_type(&base_ty) && base_ty.args.len() == 2 {
                Some(base_ty.args[1].clone())
            } else if matches!(base_ty.name.as_str(), "Array" | "List") && !base_ty.args.is_empty() {
                Some(base_ty.args[0].clone())
            } else {
                None
            }
        }
        Expr::Call { name, .. } => env.helper_ret_types.get(name).cloned(),
        Expr::Old(inner, _) => infer_full_type_expr(inner, env),
        Expr::Binary { op, left, right, span } => match op {
            BinOp::Eq
            | BinOp::NotEq
            | BinOp::Lt
            | BinOp::LtEq
            | BinOp::Gt
            | BinOp::GtEq
            | BinOp::And
            | BinOp::Or => Some(TypeExpr {
                name: "Bool".to_string(),
                args: vec![],
                decimals: None,
                span: *span,
            }),
            BinOp::Add
            | BinOp::Sub
            | BinOp::Mul
            | BinOp::Div
            | BinOp::Rem
            | BinOp::BitAnd
            | BinOp::BitOr
            | BinOp::BitXor
            | BinOp::Shl
            | BinOp::Shr => {
                let lt = infer_full_type_expr(left, env);
                let rt = infer_full_type_expr(right, env);
                match (lt, rt) {
                    (Some(l), Some(r)) => {
                        if l.decimals.is_some() {
                            Some(l)
                        } else if r.decimals.is_some() {
                            Some(r)
                        } else {
                            Some(l)
                        }
                    }
                    (Some(l), None) => Some(l),
                    (None, Some(r)) => Some(r),
                    (None, None) => None,
                }
            }
        },
        _ => None,
    }
}

fn expr_decimals(expr: &Expr, env: &CheckEnv<'_>) -> Option<u8> {
    match expr {
        Expr::Ident(n, _) => env
            .var_decimals
            .get(n)
            .copied()
            .or_else(|| env.const_types.get(n).and_then(|t| t.decimals)),
        Expr::FieldAccess { base, field, .. } => {
            let base_ty = infer_full_type_expr(base, env)?;
            env.scoped_decimals.get(&(base_ty.name, field.clone())).copied()
        }
        Expr::Index { base, .. } => {
            let base_ty = infer_full_type_expr(base, env)?;
            if is_dict_type(&base_ty) && base_ty.args.len() == 2 {
                base_ty.args[1].decimals
            } else if matches!(base_ty.name.as_str(), "Array" | "List") && !base_ty.args.is_empty() {
                base_ty.args[0].decimals
            } else {
                None
            }
        }
        Expr::Old(inner, _) => expr_decimals(inner, env),
        Expr::Call { name, .. } => env.helper_ret_types.get(name).and_then(|t| t.decimals),
        Expr::Binary { op, left, right, .. } => match op {
            BinOp::Add | BinOp::Sub => {
                let ld = expr_decimals(left, env);
                let rd = expr_decimals(right, env);
                match (ld, rd) {
                    (Some(d1), Some(d2)) if d1 == d2 => Some(d1),
                    (Some(_), Some(_)) => None,
                    (Some(d), None) | (None, Some(d)) => Some(d),
                    (None, None) => None,
                }
            }
            BinOp::Mul | BinOp::Div | BinOp::Rem => {
                let ld = expr_decimals(left, env);
                let rd = expr_decimals(right, env);
                match (ld, rd) {
                    (Some(d1), Some(d2)) if d1 == d2 => Some(d1),
                    (Some(_), Some(_)) => None,
                    (Some(d), None) | (None, Some(d)) => Some(d),
                    (None, None) => None,
                }
            }
            _ => None,
        },
        _ => None,
    }
}

fn check_expr_decimals(
    expr: &Expr,
    env: &CheckEnv<'_>,
    fn_name: &str,
    diags: &mut Vec<Diagnostic>,
) {
    match expr {
        Expr::Binary { op, left, right, span } => {
            check_expr_decimals(left, env, fn_name, diags);
            check_expr_decimals(right, env, fn_name, diags);
            if matches!(
                op,
                BinOp::Add
                    | BinOp::Sub
                    | BinOp::Eq
                    | BinOp::NotEq
                    | BinOp::Lt
                    | BinOp::LtEq
                    | BinOp::Gt
                    | BinOp::GtEq
            ) {
                if let (Some(ld), Some(rd)) = (expr_decimals(left, env), expr_decimals(right, env)) {
                    if ld != rd {
                        diags.push(Diagnostic {
                            severity: Severity::Error,
                            code: "E0204",
                            message: format!(
                                "unit mismatch in '{}': cannot combine Amount(decimals: {}) with Amount(decimals: {})",
                                fn_name, ld, rd
                            ),
                            span: *span,
                        });
                    }
                }
            }
        }
        Expr::Not(inner, _) | Expr::Old(inner, _) | Expr::FieldAccess { base: inner, .. } => {
            check_expr_decimals(inner, env, fn_name, diags);
        }
        Expr::Index { base, index, .. } => {
            check_expr_decimals(base, env, fn_name, diags);
            check_expr_decimals(index, env, fn_name, diags);
        }
        Expr::Call { args, value, .. } => {
            for arg in args {
                check_expr_decimals(arg, env, fn_name, diags);
            }
            if let Some(ev) = value {
                check_expr_decimals(ev, env, fn_name, diags);
            }
        }
        Expr::DictLiteral { entries, .. } => {
            for (k, v) in entries {
                check_expr_decimals(k, env, fn_name, diags);
                check_expr_decimals(v, env, fn_name, diags);
            }
        }
        _ => {}
    }
}

pub(crate) fn fmt_type_expr(ty: &TypeExpr) -> String {
    if ty.args.is_empty() && ty.decimals.is_none() {
        return ty.name.clone();
    }
    let mut parts: Vec<String> = ty.args.iter().map(fmt_type_expr).collect();
    if let Some(d) = ty.decimals {
        parts.push(format!("decimals: {d}"));
    }
    format!("{}<{}>", ty.name, parts.join(", "))
}

fn parse_scalar_bits(name: &str) -> Option<(u16, bool)> {
    match name {
        "u8" => Some((8, false)),
        "u16" => Some((16, false)),
        "u32" => Some((32, false)),
        "u64" => Some((64, false)),
        "u128" => Some((128, false)),
        "u256" => Some((256, false)),
        "i8" => Some((8, true)),
        "i16" => Some((16, true)),
        "i32" => Some((32, true)),
        "i64" => Some((64, true)),
        "i128" => Some((128, true)),
        "i256" => Some((256, true)),
        _ => None,
    }
}

pub(crate) struct FieldMeta {
    pub full_ty: String,
    pub bits: Option<u16>,
    pub is_signed: bool,
    pub array_len: Option<u64>,
    pub key_ty: Option<String>,
    pub val_ty: Option<String>,
}

pub(crate) fn build_field_meta(f: &Field, enum_names: &HashSet<String>) -> FieldMeta {
    let mut bits = None;
    let mut is_signed = false;
    let mut array_len = None;
    let mut key_ty = None;
    let mut val_ty = None;

    if let Some((b, s)) = parse_scalar_bits(&f.ty.name) {
        bits = Some(b);
        is_signed = s;
    } else if f.ty.name == "Amount" {
        if let Some(inner) = f.ty.args.first() {
            if let Some((b, s)) = parse_scalar_bits(&inner.name) {
                bits = Some(b);
                is_signed = s;
            }
        } else {
            bits = Some(128);
        }
    } else if enum_names.contains(&f.ty.name) {
        bits = Some(8);
    } else if f.ty.name == "Array" && f.ty.args.len() >= 2 {
        val_ty = Some(fmt_type_expr(&f.ty.args[0]));
        array_len = f.ty.args[1].name.parse::<u64>().ok();
    } else if f.ty.name == "List" && !f.ty.args.is_empty() {
        val_ty = Some(fmt_type_expr(&f.ty.args[0]));
    } else if is_dict_type(&f.ty) && f.ty.args.len() == 2 {
        key_ty = Some(fmt_type_expr(&f.ty.args[0]));
        val_ty = Some(fmt_type_expr(&f.ty.args[1]));
    }

    FieldMeta {
        full_ty: fmt_type_expr(&f.ty),
        bits,
        is_signed,
        array_len,
        key_ty,
        val_ty,
    }
}

pub fn fmt_expr(expr: &Expr) -> String {
    match expr {
        Expr::Ident(n, _) => n.clone(),
        Expr::Caller(_) => "caller".into(),
        Expr::Owner(_) => "owner".into(),
        Expr::Int(v, _) | Expr::Decimal(v, _) | Expr::Hex(v, _) => v.clone(),
        Expr::Str(v, _) => format!("\"{v}\""),
        Expr::Bool(b, _) => b.to_string(),
        Expr::FieldAccess { base, field, .. } => format!("{}.{field}", fmt_expr(base)),
        Expr::Index { base, index, .. } => format!("{}[{}]", fmt_expr(base), fmt_expr(index)),
        Expr::Binary { op, left, right, .. } => {
            let s = match op {
                BinOp::Add => "+",
                BinOp::Sub => "-",
                BinOp::Mul => "*",
                BinOp::Div => "/",
                BinOp::Rem => "%",
                BinOp::Eq => "==",
                BinOp::NotEq => "!=",
                BinOp::Lt => "<",
                BinOp::LtEq => "<=",
                BinOp::Gt => ">",
                BinOp::GtEq => ">=",
                BinOp::And => "and",
                BinOp::Or => "or",
                BinOp::BitAnd => "&",
                BinOp::BitOr => "|",
                BinOp::BitXor => "^",
                BinOp::Shl => "<<",
                BinOp::Shr => ">>",
            };
            format!("({} {s} {})", fmt_expr(left), fmt_expr(right))
        }
        Expr::Not(inner, _) => format!("not {}", fmt_expr(inner)),
        Expr::BitNot(inner, _) => format!("~{}", fmt_expr(inner)),
        Expr::ArrayLiteral { elements, .. } => {
            let elems: Vec<String> = elements.iter().map(fmt_expr).collect();
            format!("[{}]", elems.join(", "))
        }
        Expr::Old(inner, _) => format!("old({})", fmt_expr(inner)),
        Expr::Call { name, args, value, .. } => {
            let a: Vec<String> = args.iter().map(fmt_expr).collect();
            if let Some(ev) = value {
                format!("{name}({}) value {}", a.join(", "), fmt_expr(ev))
            } else {
                format!("{name}({})", a.join(", "))
            }
        }
        Expr::DictLiteral { entries, .. } => {
            let e: Vec<String> = entries.iter().map(|(k, v)| format!("{}: {}", fmt_expr(k), fmt_expr(v))).collect();
            format!("{{{}}}", e.join(", "))
        }
    }
}

pub fn is_dict_type(ty: &TypeExpr) -> bool {
    matches!(ty.name.as_str(), "Map" | "Dict")
}

fn validate_dict_type(ty: &TypeExpr, diags: &mut Vec<Diagnostic>) {
    if is_dict_type(ty) && ty.args.len() != 2 {
        diags.push(Diagnostic {
            severity: Severity::Error,
            code: "E0211",
            message: format!(
                "dictionary type '{}' expects exactly 2 type arguments <Key, Value>, found {}",
                ty.name,
                ty.args.len()
            ),
            span: ty.span,
        });
    }
    for arg in &ty.args {
        validate_dict_type(arg, diags);
    }
}

fn infer_expr_type(expr: &Expr) -> Option<&'static str> {
    match expr {
        Expr::Int(v, _) => {
            let (_, suffix) = zork_ir::mir::split_int_suffix(v);
            Some(match suffix {
                Some("u8") => "u8",
                Some("u16") => "u16",
                Some("u32") => "u32",
                Some("u64") => "u64",
                Some("u128") => "u128",
                Some("u256") => "u256",
                Some("i8") => "i8",
                Some("i16") => "i16",
                Some("i32") => "i32",
                Some("i64") => "i64",
                Some("i128") => "i128",
                Some("i256") => "i256",
                _ => "u256",
            })
        }
        Expr::Decimal(_, _) => Some("Decimal"),
        Expr::Str(_, _) => Some("String"),
        Expr::Bool(_, _) => Some("Bool"),
        Expr::Caller(_) | Expr::Owner(_) => Some("Address"),
        Expr::Hex(_, _) => Some("Bytes"),
        Expr::DictLiteral { .. } => Some("Map"),
        _ => None,
    }
}

fn is_int_type_name(name: &str) -> bool {
    matches!(
        name,
        "u8" | "u16" | "u32" | "u64" | "u128" | "u256" | "i8" | "i16" | "i32" | "i64" | "i128" | "i256" | "Amount"
    )
}

fn types_compatible(expected: &str, found: &str) -> bool {
    if expected == found {
        return true;
    }
    if is_int_type_name(expected) && is_int_type_name(found) {
        return true;
    }
    if matches!(expected, "Map" | "Dict") && matches!(found, "Map" | "Dict") {
        return true;
    }
    false
}

fn check_dict_expr(expr: &Expr, expected: Option<(&TypeExpr, &TypeExpr)>, diags: &mut Vec<Diagnostic>) {
    if let Expr::DictLiteral { entries, .. } = expr {
        let mut inferred_key: Option<String> = expected.map(|(k, _)| k.name.clone());
        let mut inferred_val: Option<String> = expected.map(|(_, v)| v.name.clone());
        for (k, v) in entries {
            if let Some(kt) = infer_expr_type(k) {
                if let Some(ref exp_k) = inferred_key {
                    if !types_compatible(exp_k, kt) {
                        diags.push(Diagnostic {
                            severity: Severity::Error,
                            code: "E0212",
                            message: format!(
                                "dictionary key type mismatch: expected '{}', found '{}'",
                                exp_k, kt
                            ),
                            span: k.span(),
                        });
                    }
                } else {
                    inferred_key = Some(kt.to_string());
                }
            }
            if let Some(vt) = infer_expr_type(v) {
                if let Some(ref exp_v) = inferred_val {
                    if !types_compatible(exp_v, vt) {
                        diags.push(Diagnostic {
                            severity: Severity::Error,
                            code: "E0213",
                            message: format!(
                                "dictionary value type mismatch: expected '{}', found '{}'",
                                exp_v, vt
                            ),
                            span: v.span(),
                        });
                    }
                } else {
                    inferred_val = Some(vt.to_string());
                }
            }
            let nested_expected = expected.and_then(|(_, vt)| {
                if is_dict_type(vt) && vt.args.len() == 2 {
                    Some((&vt.args[0], &vt.args[1]))
                } else {
                    None
                }
            });
            check_dict_expr(v, nested_expected, diags);
        }
    }
}

fn infer_expr_type_env(expr: &Expr, env: &CheckEnv<'_>) -> Option<String> {
    match expr {
        Expr::Ident(name, _) => {
            if env.locals.contains_key(name) {
                Some("Map".to_string())
            } else {
                env.scalar_locals
                    .get(name)
                    .cloned()
                    .or_else(|| env.const_types.get(name).map(|t| t.name.clone()))
            }
        }
        Expr::FieldAccess { base, field, .. } => {
            if let Expr::Ident(ename, _) = base.as_ref() {
                if env.enum_names.contains(ename) && !env.local_type_exprs.contains_key(ename) {
                    return Some(ename.clone());
                }
            }
            let base_ty = infer_full_type_expr(base, env)?;
            env.record_field_types
                .get(&(base_ty.name, field.clone()))
                .map(|t| t.name.clone())
        }
        Expr::Index { base, .. } => {
            let base_ty = infer_full_type_expr(base, env)?;
            if is_dict_type(&base_ty) && base_ty.args.len() == 2 {
                Some(base_ty.args[1].name.clone())
            } else if matches!(base_ty.name.as_str(), "Array" | "List") && !base_ty.args.is_empty() {
                Some(base_ty.args[0].name.clone())
            } else {
                None
            }
        }
        Expr::Call { name, .. } => env.helper_ret_types.get(name).map(|t| t.name.clone()),
        _ => infer_expr_type(expr).map(|s| s.to_string()),
    }
}

fn infer_dict_type_expr(expr: &Expr, env: &CheckEnv<'_>) -> Option<TypeExpr> {
    match expr {
        Expr::DictLiteral { entries, span } => {
            let (k, v) = entries.first()?;
            let kt = infer_expr_type_env(k, env)?;
            let vt_expr = infer_dict_type_expr(v, env).or_else(|| {
                infer_expr_type_env(v, env).map(|vt| TypeExpr {
                    name: vt,
                    args: vec![],
                    decimals: None,
                    span: v.span(),
                })
            })?;
            Some(TypeExpr {
                name: "Dict".to_string(),
                args: vec![
                    TypeExpr { name: kt, args: vec![], decimals: None, span: k.span() },
                    vt_expr,
                ],
                decimals: None,
                span: *span,
            })
        }
        Expr::Index { base, .. } => {
            let (_, val_ty) = lookup_dict_type(base, env)?;
            if is_dict_type(&val_ty) && val_ty.args.len() == 2 {
                Some(val_ty)
            } else {
                None
            }
        }
        _ => None,
    }
}

fn lookup_dict_type(expr: &Expr, env: &CheckEnv<'_>) -> Option<(TypeExpr, TypeExpr)> {
    match expr {
        Expr::Ident(name, _) => env.locals.get(name).cloned(),
        Expr::FieldAccess { base, field, .. } => {
            if let Some(base_ty) = infer_full_type_expr(base, env) {
                if let Some(kv) = env.fields.get(&(base_ty.name, field.clone())) {
                    return Some(kv.clone());
                }
                return None;
            }
            if let Expr::Ident(bname, _) = base.as_ref() {
                if let Some(rec_ty) = env.record_vars.get(bname) {
                    if let Some(kv) = env.fields.get(&(rec_ty.clone(), field.clone())) {
                        return Some(kv.clone());
                    }
                    // Known record type does not have this dict field — do not leak another entity's field.
                    return None;
                }
            }
            env.fallback_fields.get(field).cloned()
        }
        Expr::Index { base, .. } => {
            let (_, val_ty) = lookup_dict_type(base, env)?;
            if is_dict_type(&val_ty) && val_ty.args.len() == 2 {
                Some((val_ty.args[0].clone(), val_ty.args[1].clone()))
            } else {
                None
            }
        }
        _ => None,
    }
}

fn check_dict_index(
    base: &Expr,
    index: &Expr,
    env: &CheckEnv<'_>,
    diags: &mut Vec<Diagnostic>,
) -> Option<(TypeExpr, TypeExpr)> {
    let (kt, vt) = lookup_dict_type(base, env)?;
    if let Some(idx_ty) = infer_expr_type_env(index, env) {
        if !types_compatible(&kt.name, &idx_ty) {
            diags.push(Diagnostic {
                severity: Severity::Error,
                code: "E0214",
                message: format!(
                    "dictionary index key type mismatch: expected '{}', found '{}'",
                    kt.name, idx_ty
                ),
                span: index.span(),
            });
        }
    }
    Some((kt, vt))
}

fn check_expr_dict_indexes(expr: &Expr, env: &CheckEnv<'_>, diags: &mut Vec<Diagnostic>) {
    match expr {
        Expr::Index { base, index, .. } => {
            check_expr_dict_indexes(base, env, diags);
            check_expr_dict_indexes(index, env, diags);
            check_dict_index(base, index, env, diags);
        }
        Expr::FieldAccess { base, .. } => check_expr_dict_indexes(base, env, diags),
        Expr::Binary { left, right, .. } => {
            check_expr_dict_indexes(left, env, diags);
            check_expr_dict_indexes(right, env, diags);
        }
        Expr::Not(inner, _) | Expr::Old(inner, _) => check_expr_dict_indexes(inner, env, diags),
        Expr::Call { args, value, .. } => {
            for a in args {
                check_expr_dict_indexes(a, env, diags);
            }
            if let Some(ev) = value {
                check_expr_dict_indexes(ev, env, diags);
            }
        }
        Expr::DictLiteral { entries, .. } => {
            for (k, v) in entries {
                check_expr_dict_indexes(k, env, diags);
                check_expr_dict_indexes(v, env, diags);
            }
        }
        _ => {}
    }
}

/// Merges non-conflicting type, constant, role, event, error, and helper declarations
/// from imported contracts into `target`. Existing declarations in `target` take precedence.
pub fn merge_imported_contracts(target: &mut Contract, imported: &[Contract]) {
    let mut existing_consts = HashSet::new();
    let mut existing_roles = HashSet::new();
    let mut existing_types = HashSet::new();
    let mut existing_events = HashSet::new();
    let mut existing_errors = HashSet::new();
    let mut existing_helpers = HashSet::new();

    for item in &target.items {
        match item {
            ContractItem::Const(c) => { existing_consts.insert(c.name.clone()); }
            ContractItem::Role(r) => { existing_roles.insert(r.name.clone()); }
            ContractItem::Enum(e) => { existing_types.insert(e.name.clone()); }
            ContractItem::Entity(e) => { existing_types.insert(e.name.clone()); }
            ContractItem::Resource(r) => { existing_types.insert(r.name.clone()); }
            ContractItem::Struct(s) => { existing_types.insert(s.name.clone()); }
            ContractItem::Event(e) => { existing_events.insert(e.name.clone()); }
            ContractItem::Error(e) => { existing_errors.insert(e.name.clone()); }
            ContractItem::Helper(h) => { existing_helpers.insert(h.name.clone()); }
            _ => {}
        }
    }

    let mut to_prepend = Vec::new();
    for imp in imported {
        for item in &imp.items {
            match item {
                ContractItem::Const(c) if existing_consts.insert(c.name.clone()) => {
                    to_prepend.push(item.clone());
                }
                ContractItem::Role(r) if existing_roles.insert(r.name.clone()) => {
                    to_prepend.push(item.clone());
                }
                ContractItem::Enum(e) if existing_types.insert(e.name.clone()) => {
                    to_prepend.push(item.clone());
                }
                ContractItem::Entity(e) if existing_types.insert(e.name.clone()) => {
                    to_prepend.push(item.clone());
                }
                ContractItem::Resource(r) if existing_types.insert(r.name.clone()) => {
                    to_prepend.push(item.clone());
                }
                ContractItem::Struct(s) if existing_types.insert(s.name.clone()) => {
                    to_prepend.push(item.clone());
                }
                ContractItem::Event(e) if existing_events.insert(e.name.clone()) => {
                    to_prepend.push(item.clone());
                }
                ContractItem::Error(e) if existing_errors.insert(e.name.clone()) => {
                    to_prepend.push(item.clone());
                }
                ContractItem::Helper(h) if existing_helpers.insert(h.name.clone()) => {
                    to_prepend.push(item.clone());
                }
                _ => {}
            }
        }
    }

    if !to_prepend.is_empty() {
        to_prepend.append(&mut target.items);
        target.items = to_prepend;
    }
}

/// Validates that every typed integer literal (`u8`..`u256`, `i8`..`i256`) fits within
/// its declared bit width and signedness (emitting `E0221` on overflow or negative unsigned).
fn check_contract_old_usage(contract: &Contract, diags: &mut Vec<Diagnostic>) {
    for item in &contract.items {
        match item {
            ContractItem::Const(c) => check_no_old_expr(&c.value, diags),
            ContractItem::Role(r) => check_no_old_expr(&r.target, diags),
            ContractItem::Enum(_) | ContractItem::Event(_) | ContractItem::Error(_) => {}
            ContractItem::Entity(e) => {
                for seed in &e.seeds {
                    check_no_old_expr(seed, diags);
                }
                for f in &e.fields {
                    if let Some(def) = &f.default {
                        check_no_old_expr(def, diags);
                    }
                }
            }
            ContractItem::Resource(r) => {
                for f in &r.fields {
                    if let Some(def) = &f.default {
                        check_no_old_expr(def, diags);
                    }
                }
            }
            ContractItem::Struct(s) => {
                for f in &s.fields {
                    if let Some(def) = &f.default {
                        check_no_old_expr(def, diags);
                    }
                }
            }
            ContractItem::Invariant(inv) => check_no_old_expr(&inv.condition, diags),
            ContractItem::Init(init) => {
                for req in &init.requires {
                    check_no_old_expr(&req.condition, diags);
                    if let Some(err) = &req.error {
                        check_no_old_expr(err, diags);
                    }
                }
                check_no_old_stmts(&init.body, diags);
            }
            ContractItem::Action(a) => {
                if let Some(AuthClause::Expr(e)) = &a.by {
                    check_no_old_expr(e, diags);
                }
                if let Some(auto) = &a.automated {
                    check_no_old_expr(&auto.interval, diags);
                    if let Some(cond) = &auto.condition {
                        check_no_old_expr(cond, diags);
                    }
                }
                for req in &a.requires {
                    check_no_old_expr(&req.condition, diags);
                    if let Some(err) = &req.error {
                        check_no_old_expr(err, diags);
                    }
                }
                check_no_old_stmts(&a.body, diags);
                // Note: a.ensures is the ONLY place where old(...) is valid.
                for em in &a.emits {
                    for arg in &em.args {
                        check_no_old_expr(arg, diags);
                    }
                }
            }
            ContractItem::View(v) => check_no_old_stmts(&v.body, diags),
            ContractItem::Helper(h) => check_no_old_stmts(&h.body, diags),
        }
    }
}

fn compute_pure_helpers(contract: &Contract, helper_names: &HashSet<String>) -> HashSet<String> {
    let helpers: Vec<&HelperDecl> = contract
        .items
        .iter()
        .filter_map(|item| match item {
            ContractItem::Helper(h) => Some(h),
            _ => None,
        })
        .collect();

    // Start optimistic: assume all helpers are pure, then iteratively drop any
    // helper that mutates state or calls a non-pure/external function.
    let mut pure: HashSet<String> = helper_names.clone();
    loop {
        let mut changed = false;
        for h in &helpers {
            if !pure.contains(&h.name) {
                continue;
            }
            if !stmts_are_pure(&h.body, &pure) {
                pure.remove(&h.name);
                changed = true;
            }
        }
        if !changed {
            break;
        }
    }
    pure
}

fn stmts_are_pure(stmts: &[Stmt], pure_helpers: &HashSet<String>) -> bool {
    stmts.iter().all(|stmt| match stmt {
        Stmt::Let { value, .. } => expr_is_pure(value, pure_helpers),
        Stmt::Return { value: Some(v), .. } => expr_is_pure(v, pure_helpers),
        Stmt::Return { value: None, .. } => true,
        Stmt::Fail { reason, .. } => expr_is_pure(reason, pure_helpers),
        Stmt::Expr { expr, .. } => expr_is_pure(expr, pure_helpers),
        Stmt::If { cond, then_body, else_body, .. } => {
            expr_is_pure(cond, pure_helpers)
                && stmts_are_pure(then_body, pure_helpers)
                && stmts_are_pure(else_body, pure_helpers)
        }
        Stmt::Match { subject, arms, .. } => {
            expr_is_pure(subject, pure_helpers)
                && arms.iter().all(|a| stmts_are_pure(&a.body, pure_helpers))
        }
        Stmt::For { iter, body, .. } => {
            expr_is_pure(iter, pure_helpers) && stmts_are_pure(body, pure_helpers)
        }
        Stmt::Assign { .. }
        | Stmt::Transfer { .. }
        | Stmt::Mint { .. }
        | Stmt::Burn { .. }
        | Stmt::Create { .. }
        | Stmt::Destroy { .. }
        | Stmt::Call { .. } => false,
    })
}

fn expr_is_pure(expr: &Expr, pure_helpers: &HashSet<String>) -> bool {
    match expr {
        Expr::Call { name, args, value, .. } => {
            value.is_none()
                && pure_helpers.contains(name)
                && args.iter().all(|a| expr_is_pure(a, pure_helpers))
        }
        Expr::Binary { left, right, .. } => {
            expr_is_pure(left, pure_helpers) && expr_is_pure(right, pure_helpers)
        }
        Expr::Not(inner, _) | Expr::BitNot(inner, _) | Expr::Old(inner, _) | Expr::FieldAccess { base: inner, .. } => {
            expr_is_pure(inner, pure_helpers)
        }
        Expr::ArrayLiteral { elements, .. } => {
            elements.iter().all(|e| expr_is_pure(e, pure_helpers))
        }
        Expr::Index { base, index, .. } => {
            expr_is_pure(base, pure_helpers) && expr_is_pure(index, pure_helpers)
        }
        Expr::DictLiteral { entries, .. } => entries
            .iter()
            .all(|(k, v)| expr_is_pure(k, pure_helpers) && expr_is_pure(v, pure_helpers)),
        Expr::Ident(..)
        | Expr::Caller(_)
        | Expr::Owner(_)
        | Expr::Bool(..)
        | Expr::Int(..)
        | Expr::Decimal(..)
        | Expr::Hex(..)
        | Expr::Str(..) => true,
    }
}

fn check_no_calls_in_view_expr(
    expr: &Expr,
    fn_name: &str,
    pure_helpers: &HashSet<String>,
    diags: &mut Vec<Diagnostic>,
) {
    match expr {
        Expr::Call { name, args, value, span } => {
            if value.is_some() || !pure_helpers.contains(name) {
                diags.push(Diagnostic {
                    severity: Severity::Error,
                    code: "E0206",
                    message: format!(
                        "view '{}' must be pure and cannot mutate state or call externally",
                        fn_name
                    ),
                    span: *span,
                });
            }
            for arg in args {
                check_no_calls_in_view_expr(arg, fn_name, pure_helpers, diags);
            }
            if let Some(ev) = value {
                check_no_calls_in_view_expr(ev, fn_name, pure_helpers, diags);
            }
        }
        Expr::Binary { left, right, .. } => {
            check_no_calls_in_view_expr(left, fn_name, pure_helpers, diags);
            check_no_calls_in_view_expr(right, fn_name, pure_helpers, diags);
        }
        Expr::BitNot(inner, _) => {
            check_no_calls_in_view_expr(inner, fn_name, pure_helpers, diags);
        }
        Expr::ArrayLiteral { elements, .. } => {
            for e in elements {
                check_no_calls_in_view_expr(e, fn_name, pure_helpers, diags);
            }
        }
        Expr::Not(inner, _) | Expr::Old(inner, _) | Expr::FieldAccess { base: inner, .. } => {
            check_no_calls_in_view_expr(inner, fn_name, pure_helpers, diags);
        }
        Expr::Index { base, index, .. } => {
            check_no_calls_in_view_expr(base, fn_name, pure_helpers, diags);
            check_no_calls_in_view_expr(index, fn_name, pure_helpers, diags);
        }
        Expr::DictLiteral { entries, .. } => {
            for (k, v) in entries {
                check_no_calls_in_view_expr(k, fn_name, pure_helpers, diags);
                check_no_calls_in_view_expr(v, fn_name, pure_helpers, diags);
            }
        }
        Expr::Ident(..)
        | Expr::Caller(_)
        | Expr::Owner(_)
        | Expr::Bool(..)
        | Expr::Int(..)
        | Expr::Decimal(..)
        | Expr::Hex(..)
        | Expr::Str(..) => {}
    }
}

const MAX_HELPER_INLINE_DEPTH: usize = 8;

fn check_helper_calls_in_contract(
    contract: &Contract,
    helper_names: &HashSet<String>,
    diags: &mut Vec<Diagnostic>,
) {
    if helper_names.is_empty() {
        return;
    }

    let mut helper_callees: HashMap<String, Vec<(String, zork_diagnostics::Span)>> =
        HashMap::new();
    for item in &contract.items {
        match item {
            ContractItem::Helper(h) => {
                let mut callees = Vec::new();
                check_helper_calls_in_stmts(
                    &h.body,
                    helper_names,
                    &mut Some(&mut callees),
                    diags,
                );
                helper_callees.insert(h.name.clone(), callees);
            }
            ContractItem::Init(init) => {
                check_helper_calls_in_stmts(&init.body, helper_names, &mut None, diags);
            }
            ContractItem::Action(action) => {
                check_helper_calls_in_stmts(&action.body, helper_names, &mut None, diags);
                for req in &action.requires {
                    check_helper_calls_in_expr(&req.condition, helper_names, &mut None, diags);
                }
            }
            ContractItem::View(view) => {
                check_helper_calls_in_stmts(&view.body, helper_names, &mut None, diags);
            }
            _ => {}
        }
    }

    // Check for recursive cycles and chains deeper than MAX_HELPER_INLINE_DEPTH.
    fn dfs_helper(
        name: &str,
        callees: &HashMap<String, Vec<(String, zork_diagnostics::Span)>>,
        stack: &mut Vec<String>,
        reported: &mut HashSet<String>,
        diags: &mut Vec<Diagnostic>,
    ) {
        let Some(edges) = callees.get(name) else {
            return;
        };
        for (callee, span) in edges {
            if stack.contains(callee) {
                let key = format!("cycle:{name}->{callee}");
                if reported.insert(key) {
                    diags.push(Diagnostic {
                        severity: Severity::Error,
                        code: "E0226",
                        message: format!(
                            "recursive helper call cycle involving '{}' -> '{}' is not supported",
                            name, callee
                        ),
                        span: *span,
                    });
                }
                continue;
            }
            if stack.len() >= MAX_HELPER_INLINE_DEPTH {
                let key = format!("depth:{name}->{callee}");
                if reported.insert(key) {
                    diags.push(Diagnostic {
                        severity: Severity::Error,
                        code: "E0226",
                        message: format!(
                            "helper inline depth limit ({MAX_HELPER_INLINE_DEPTH}) exceeded calling '{callee}' from '{name}'"
                        ),
                        span: *span,
                    });
                }
                continue;
            }
            stack.push(callee.clone());
            dfs_helper(callee, callees, stack, reported, diags);
            stack.pop();
        }
    }

    let mut reported = HashSet::new();
    for item in &contract.items {
        if let ContractItem::Helper(h) = item {
            let mut stack = vec![h.name.clone()];
            dfs_helper(&h.name, &helper_callees, &mut stack, &mut reported, diags);
        }
    }
}

fn check_helper_calls_in_stmts(
    stmts: &[Stmt],
    helper_names: &HashSet<String>,
    callees: &mut Option<&mut Vec<(String, zork_diagnostics::Span)>>,
    diags: &mut Vec<Diagnostic>,
) {
    for stmt in stmts {
        match stmt {
            Stmt::Call { target, args, value, span } => {
                if helper_names.contains(target) {
                    if let Some(ev) = value {
                        diags.push(Diagnostic {
                            severity: Severity::Error,
                            code: "E0225",
                            message: format!(
                                "cannot attach `value` to local helper call '{}'",
                                target
                            ),
                            span: ev.span(),
                        });
                    }
                    if let Some(list) = callees.as_deref_mut() {
                        list.push((target.clone(), *span));
                    }
                }
                for arg in args {
                    check_helper_calls_in_expr(arg, helper_names, callees, diags);
                }
                if let Some(ev) = value {
                    check_helper_calls_in_expr(ev, helper_names, callees, diags);
                }
            }
            Stmt::Let { value, .. } => check_helper_calls_in_expr(value, helper_names, callees, diags),
            Stmt::Match { subject, arms, .. } => {
                check_helper_calls_in_expr(subject, helper_names, callees, diags);
                for arm in arms {
                    check_helper_calls_in_stmts(&arm.body, helper_names, callees, diags);
                }
            }
            Stmt::Assign { target, value, .. } => {
                check_helper_calls_in_expr(target, helper_names, callees, diags);
                check_helper_calls_in_expr(value, helper_names, callees, diags);
            }
            Stmt::Transfer { amount, from, to, .. } => {
                check_helper_calls_in_expr(amount, helper_names, callees, diags);
                check_helper_calls_in_expr(from, helper_names, callees, diags);
                check_helper_calls_in_expr(to, helper_names, callees, diags);
            }
            Stmt::Mint { amount, to, .. } => {
                check_helper_calls_in_expr(amount, helper_names, callees, diags);
                check_helper_calls_in_expr(to, helper_names, callees, diags);
            }
            Stmt::Burn { amount, from, .. } => {
                check_helper_calls_in_expr(amount, helper_names, callees, diags);
                check_helper_calls_in_expr(from, helper_names, callees, diags);
            }
            Stmt::Create { fields, .. } => {
                for (_, val) in fields {
                    check_helper_calls_in_expr(val, helper_names, callees, diags);
                }
            }
            Stmt::Destroy { target, .. } => check_helper_calls_in_expr(target, helper_names, callees, diags),
            Stmt::Fail { reason, .. } => check_helper_calls_in_expr(reason, helper_names, callees, diags),
            Stmt::Return { value: Some(v), .. } => check_helper_calls_in_expr(v, helper_names, callees, diags),
            Stmt::Return { value: None, .. } => {}
            Stmt::Expr { expr, .. } => check_helper_calls_in_expr(expr, helper_names, callees, diags),
            Stmt::If { cond, then_body, else_body, .. } => {
                check_helper_calls_in_expr(cond, helper_names, callees, diags);
                check_helper_calls_in_stmts(then_body, helper_names, callees, diags);
                check_helper_calls_in_stmts(else_body, helper_names, callees, diags);
            }
            Stmt::For { iter, body, .. } => {
                check_helper_calls_in_expr(iter, helper_names, callees, diags);
                check_helper_calls_in_stmts(body, helper_names, callees, diags);
            }
        }
    }
}

fn check_helper_calls_in_expr(
    expr: &Expr,
    helper_names: &HashSet<String>,
    callees: &mut Option<&mut Vec<(String, zork_diagnostics::Span)>>,
    diags: &mut Vec<Diagnostic>,
) {
    match expr {
        Expr::Call { name, args, value, span } => {
            if helper_names.contains(name) {
                if let Some(ev) = value {
                    diags.push(Diagnostic {
                        severity: Severity::Error,
                        code: "E0225",
                        message: format!(
                            "cannot attach `value` to local helper call '{}'",
                            name
                        ),
                        span: ev.span(),
                    });
                }
                if let Some(list) = callees.as_deref_mut() {
                    list.push((name.clone(), *span));
                }
            }
            for arg in args {
                check_helper_calls_in_expr(arg, helper_names, callees, diags);
            }
            if let Some(ev) = value {
                check_helper_calls_in_expr(ev, helper_names, callees, diags);
            }
        }
        Expr::Binary { left, right, .. } => {
            check_helper_calls_in_expr(left, helper_names, callees, diags);
            check_helper_calls_in_expr(right, helper_names, callees, diags);
        }
        Expr::BitNot(inner, _) => {
            check_helper_calls_in_expr(inner, helper_names, callees, diags);
        }
        Expr::ArrayLiteral { elements, .. } => {
            for e in elements {
                check_helper_calls_in_expr(e, helper_names, callees, diags);
            }
        }
        Expr::Not(inner, _) | Expr::Old(inner, _) | Expr::FieldAccess { base: inner, .. } => {
            check_helper_calls_in_expr(inner, helper_names, callees, diags);
        }
        Expr::Index { base, index, .. } => {
            check_helper_calls_in_expr(base, helper_names, callees, diags);
            check_helper_calls_in_expr(index, helper_names, callees, diags);
        }
        Expr::DictLiteral { entries, .. } => {
            for (k, v) in entries {
                check_helper_calls_in_expr(k, helper_names, callees, diags);
                check_helper_calls_in_expr(v, helper_names, callees, diags);
            }
        }
        Expr::Ident(..)
        | Expr::Caller(_)
        | Expr::Owner(_)
        | Expr::Bool(..)
        | Expr::Int(..)
        | Expr::Decimal(..)
        | Expr::Hex(..)
        | Expr::Str(..) => {}
    }
}

fn check_no_old_stmts(stmts: &[Stmt], diags: &mut Vec<Diagnostic>) {
    for stmt in stmts {
        match stmt {
            Stmt::Let { value, .. } => check_no_old_expr(value, diags),
            Stmt::Match { subject, arms, .. } => {
                check_no_old_expr(subject, diags);
                for arm in arms {
                    check_no_old_stmts(&arm.body, diags);
                }
            }
            Stmt::Assign { target, value, .. } => {
                check_no_old_expr(target, diags);
                check_no_old_expr(value, diags);
            }
            Stmt::If { cond, then_body, else_body, .. } => {
                check_no_old_expr(cond, diags);
                check_no_old_stmts(then_body, diags);
                check_no_old_stmts(else_body, diags);
            }
            Stmt::For { iter, body, .. } => {
                check_no_old_expr(iter, diags);
                check_no_old_stmts(body, diags);
            }
            Stmt::Transfer { amount, from, to, .. } => {
                check_no_old_expr(amount, diags);
                check_no_old_expr(from, diags);
                check_no_old_expr(to, diags);
            }
            Stmt::Mint { amount, to, .. } => {
                check_no_old_expr(amount, diags);
                check_no_old_expr(to, diags);
            }
            Stmt::Burn { amount, from, .. } => {
                check_no_old_expr(amount, diags);
                check_no_old_expr(from, diags);
            }
            Stmt::Create { fields, .. } => {
                for (_, val) in fields {
                    check_no_old_expr(val, diags);
                }
            }
            Stmt::Destroy { target, .. } => check_no_old_expr(target, diags),
            Stmt::Call { args, value, .. } => {
                for arg in args {
                    check_no_old_expr(arg, diags);
                }
                if let Some(ev) = value {
                    check_no_old_expr(ev, diags);
                }
            }
            Stmt::Fail { reason, .. } => check_no_old_expr(reason, diags),
            Stmt::Return { value: Some(v), .. } => check_no_old_expr(v, diags),
            Stmt::Return { value: None, .. } => {}
            Stmt::Expr { expr, .. } => check_no_old_expr(expr, diags),
        }
    }
}

fn check_no_old_expr(expr: &Expr, diags: &mut Vec<Diagnostic>) {
    match expr {
        Expr::Old(inner, span) => {
            diags.push(Diagnostic {
                severity: Severity::Error,
                code: "E0223",
                message: "'old(...)' is only allowed inside 'ensures' clauses".to_string(),
                span: *span,
            });
            check_no_old_expr(inner, diags);
        }
        Expr::Not(inner, _) | Expr::BitNot(inner, _) | Expr::FieldAccess { base: inner, .. } => {
            check_no_old_expr(inner, diags)
        }
        Expr::ArrayLiteral { elements, .. } => {
            for e in elements {
                check_no_old_expr(e, diags);
            }
        }
        Expr::Binary { left, right, .. } => {
            check_no_old_expr(left, diags);
            check_no_old_expr(right, diags);
        }
        Expr::Index { base, index, .. } => {
            check_no_old_expr(base, diags);
            check_no_old_expr(index, diags);
        }
        Expr::Call { args, value, .. } => {
            for arg in args {
                check_no_old_expr(arg, diags);
            }
            if let Some(ev) = value {
                check_no_old_expr(ev, diags);
            }
        }
        Expr::DictLiteral { entries, .. } => {
            for (k, v) in entries {
                check_no_old_expr(k, diags);
                check_no_old_expr(v, diags);
            }
        }
        Expr::Ident(..)
        | Expr::Caller(_)
        | Expr::Owner(_)
        | Expr::Bool(..)
        | Expr::Int(..)
        | Expr::Decimal(..)
        | Expr::Hex(..)
        | Expr::Str(..) => {}
    }
}

fn check_contract_int_literal_ranges(contract: &Contract, diags: &mut Vec<Diagnostic>) {
    for item in &contract.items {
        match item {
            ContractItem::Const(c) => check_expr_int_literal_ranges(&c.value, diags),
            ContractItem::Role(r) => check_expr_int_literal_ranges(&r.target, diags),
            ContractItem::Enum(_) | ContractItem::Event(_) | ContractItem::Error(_) => {}
            ContractItem::Entity(e) => {
                for seed in &e.seeds {
                    check_expr_int_literal_ranges(seed, diags);
                }
                for f in &e.fields {
                    if let Some(def) = &f.default {
                        check_expr_int_literal_ranges(def, diags);
                    }
                }
            }
            ContractItem::Resource(r) => {
                for f in &r.fields {
                    if let Some(def) = &f.default {
                        check_expr_int_literal_ranges(def, diags);
                    }
                }
            }
            ContractItem::Struct(s) => {
                for f in &s.fields {
                    if let Some(def) = &f.default {
                        check_expr_int_literal_ranges(def, diags);
                    }
                }
            }
            ContractItem::Invariant(inv) => check_expr_int_literal_ranges(&inv.condition, diags),
            ContractItem::Init(init) => {
                for req in &init.requires {
                    check_expr_int_literal_ranges(&req.condition, diags);
                    if let Some(err) = &req.error {
                        check_expr_int_literal_ranges(err, diags);
                    }
                }
                check_stmts_int_literal_ranges(&init.body, diags);
            }
            ContractItem::Action(a) => {
                if let Some(AuthClause::Expr(e)) = &a.by {
                    check_expr_int_literal_ranges(e, diags);
                }
                if let Some(auto) = &a.automated {
                    check_expr_int_literal_ranges(&auto.interval, diags);
                    if let Some(cond) = &auto.condition {
                        check_expr_int_literal_ranges(cond, diags);
                    }
                }
                for req in &a.requires {
                    check_expr_int_literal_ranges(&req.condition, diags);
                    if let Some(err) = &req.error {
                        check_expr_int_literal_ranges(err, diags);
                    }
                }
                check_stmts_int_literal_ranges(&a.body, diags);
                for ens in &a.ensures {
                    check_expr_int_literal_ranges(ens, diags);
                }
                for em in &a.emits {
                    for arg in &em.args {
                        check_expr_int_literal_ranges(arg, diags);
                    }
                }
            }
            ContractItem::View(v) => check_stmts_int_literal_ranges(&v.body, diags),
            ContractItem::Helper(h) => check_stmts_int_literal_ranges(&h.body, diags),
        }
    }
}

fn check_stmts_int_literal_ranges(stmts: &[Stmt], diags: &mut Vec<Diagnostic>) {
    for stmt in stmts {
        match stmt {
            Stmt::Let { value, .. } => check_expr_int_literal_ranges(value, diags),
            Stmt::Match { subject, arms, .. } => {
                check_expr_int_literal_ranges(subject, diags);
                for arm in arms {
                    check_stmts_int_literal_ranges(&arm.body, diags);
                }
            }
            Stmt::Assign { target, value, .. } => {
                check_expr_int_literal_ranges(target, diags);
                check_expr_int_literal_ranges(value, diags);
            }
            Stmt::If { cond, then_body, else_body, .. } => {
                check_expr_int_literal_ranges(cond, diags);
                check_stmts_int_literal_ranges(then_body, diags);
                check_stmts_int_literal_ranges(else_body, diags);
            }
            Stmt::For { iter, body, .. } => {
                check_expr_int_literal_ranges(iter, diags);
                check_stmts_int_literal_ranges(body, diags);
            }
            Stmt::Transfer { amount, from, to, .. } => {
                check_expr_int_literal_ranges(amount, diags);
                check_expr_int_literal_ranges(from, diags);
                check_expr_int_literal_ranges(to, diags);
            }
            Stmt::Mint { amount, to, .. } => {
                check_expr_int_literal_ranges(amount, diags);
                check_expr_int_literal_ranges(to, diags);
            }
            Stmt::Burn { amount, from, .. } => {
                check_expr_int_literal_ranges(amount, diags);
                check_expr_int_literal_ranges(from, diags);
            }
            Stmt::Create { fields, .. } => {
                for (_, val) in fields {
                    check_expr_int_literal_ranges(val, diags);
                }
            }
            Stmt::Destroy { target, .. } => check_expr_int_literal_ranges(target, diags),
            Stmt::Call { args, value, .. } => {
                for arg in args {
                    check_expr_int_literal_ranges(arg, diags);
                }
                if let Some(ev) = value {
                    check_expr_int_literal_ranges(ev, diags);
                }
            }
            Stmt::Fail { reason, .. } => check_expr_int_literal_ranges(reason, diags),
            Stmt::Return { value: Some(v), .. } => check_expr_int_literal_ranges(v, diags),
            Stmt::Return { value: None, .. } => {}
            Stmt::Expr { expr, .. } => check_expr_int_literal_ranges(expr, diags),
        }
    }
}

fn check_expr_int_literal_ranges(expr: &Expr, diags: &mut Vec<Diagnostic>) {
    match expr {
        Expr::Int(v, span) | Expr::Hex(v, span) => {
            validate_typed_int_literal(v, false, *span, diags);
        }
        Expr::Binary { op: BinOp::Sub, left, right, span }
            if matches!(left.as_ref(), Expr::Int(z, _) if z == "0") =>
        {
            match right.as_ref() {
                Expr::Int(v, _) | Expr::Hex(v, _) => {
                    validate_typed_int_literal(v, true, *span, diags);
                }
                other => check_expr_int_literal_ranges(other, diags),
            }
        }
        Expr::Binary { left, right, .. } => {
            check_expr_int_literal_ranges(left, diags);
            check_expr_int_literal_ranges(right, diags);
        }
        Expr::FieldAccess { base: inner, .. }
        | Expr::Not(inner, _)
        | Expr::BitNot(inner, _)
        | Expr::Old(inner, _) => check_expr_int_literal_ranges(inner, diags),
        Expr::ArrayLiteral { elements, .. } => {
            for e in elements {
                check_expr_int_literal_ranges(e, diags);
            }
        }
        Expr::Index { base, index, .. } => {
            check_expr_int_literal_ranges(base, diags);
            check_expr_int_literal_ranges(index, diags);
        }
        Expr::Call { args, value, .. } => {
            for arg in args {
                check_expr_int_literal_ranges(arg, diags);
            }
            if let Some(ev) = value {
                check_expr_int_literal_ranges(ev, diags);
            }
        }
        Expr::DictLiteral { entries, .. } => {
            for (k, v) in entries {
                check_expr_int_literal_ranges(k, diags);
                check_expr_int_literal_ranges(v, diags);
            }
        }
        Expr::Decimal(v, span) => {
            diags.push(Diagnostic {
                severity: Severity::Error,
                code: "E0222",
                message: format!(
                    "decimal literal '{v}' is not supported; use scaled integer units with Amount<T, decimals: N>"
                ),
                span: *span,
            });
        }
        Expr::Ident(..) | Expr::Caller(_) | Expr::Owner(_) | Expr::Str(..) | Expr::Bool(..) => {}
    }
}

fn validate_typed_int_literal(
    raw: &str,
    negated: bool,
    span: zork_diagnostics::Span,
    diags: &mut Vec<Diagnostic>,
) {
    let (digits, Some(suffix)) = zork_ir::mir::split_int_suffix(raw) else {
        return;
    };
    let (is_signed, bits): (bool, u16) = match suffix {
        "u8" => (false, 8),
        "u16" => (false, 16),
        "u32" => (false, 32),
        "u64" => (false, 64),
        "u128" => (false, 128),
        "u256" => (false, 256),
        "i8" => (true, 8),
        "i16" => (true, 16),
        "i32" => (true, 32),
        "i64" => (true, 64),
        "i128" => (true, 128),
        "i256" => (true, 256),
        _ => return,
    };
    let display = if negated {
        format!("-{raw}")
    } else {
        raw.to_string()
    };
    if !is_signed && negated {
        diags.push(Diagnostic {
            severity: Severity::Error,
            code: "E0221",
            message: format!(
                "negative integer literal '{display}' is invalid for unsigned type {suffix}"
            ),
            span,
        });
        return;
    }
    let Some(mag) = parse_u256_magnitude(digits) else {
        diags.push(Diagnostic {
            severity: Severity::Error,
            code: "E0221",
            message: format!(
                "integer literal '{display}' is out of range for {suffix}"
            ),
            span,
        });
        return;
    };
    let max_mag = if is_signed {
        let pos_max = u256_max_signed(bits);
        if negated {
            u256_add_one(pos_max)
        } else {
            pos_max
        }
    } else {
        u256_max_unsigned(bits)
    };
    if mag > max_mag {
        let msg = if is_signed && bits < 128 {
            let min_v = -(1i128 << (bits - 1));
            let max_v = (1i128 << (bits - 1)) - 1;
            format!("integer literal '{display}' is out of range for {suffix} ({min_v}..={max_v})")
        } else if !is_signed && bits < 128 {
            let max_v = (1u128 << bits) - 1;
            format!("integer literal '{display}' is out of range for {suffix} (0..={max_v})")
        } else {
            format!("integer literal '{display}' is out of range for {suffix}")
        };
        diags.push(Diagnostic {
            severity: Severity::Error,
            code: "E0221",
            message: msg,
            span,
        });
    }
}

/// Big-endian `[u64; 4]` unsigned 256-bit magnitude parser (decimal or `0x`-prefixed hex).
fn parse_u256_magnitude(digits: &str) -> Option<[u64; 4]> {
    let trimmed = digits.trim();
    if trimmed.is_empty() {
        return None;
    }
    let mut acc = [0u64; 4];
    if let Some(hex) = trimmed.strip_prefix("0x").or_else(|| trimmed.strip_prefix("0X")) {
        if hex.is_empty() {
            return None;
        }
        for b in hex.bytes() {
            let nibble = match b {
                b'0'..=b'9' => (b - b'0') as u64,
                b'a'..=b'f' => (b - b'a' + 10) as u64,
                b'A'..=b'F' => (b - b'A' + 10) as u64,
                _ => return None,
            };
            if acc[0] >> 60 != 0 {
                return None;
            }
            let c0 = acc[1] >> 60;
            let c1 = acc[2] >> 60;
            let c2 = acc[3] >> 60;
            acc[0] = (acc[0] << 4) | c0;
            acc[1] = (acc[1] << 4) | c1;
            acc[2] = (acc[2] << 4) | c2;
            acc[3] = (acc[3] << 4) | nibble;
        }
        return Some(acc);
    }
    for b in trimmed.bytes() {
        if !b.is_ascii_digit() {
            return None;
        }
        let mut carry = (b - b'0') as u128;
        for limb in acc.iter_mut().rev() {
            let prod = (*limb as u128) * 10 + carry;
            *limb = prod as u64;
            carry = prod >> 64;
        }
        if carry != 0 {
            return None;
        }
    }
    Some(acc)
}

fn u256_max_unsigned(bits: u16) -> [u64; 4] {
    match bits {
        8 => [0, 0, 0, u8::MAX as u64],
        16 => [0, 0, 0, u16::MAX as u64],
        32 => [0, 0, 0, u32::MAX as u64],
        64 => [0, 0, 0, u64::MAX],
        128 => [0, 0, u64::MAX, u64::MAX],
        256 => [u64::MAX, u64::MAX, u64::MAX, u64::MAX],
        _ => [0, 0, 0, 0],
    }
}

fn u256_max_signed(bits: u16) -> [u64; 4] {
    match bits {
        8 => [0, 0, 0, i8::MAX as u64],
        16 => [0, 0, 0, i16::MAX as u64],
        32 => [0, 0, 0, i32::MAX as u64],
        64 => [0, 0, 0, i64::MAX as u64],
        128 => [0, 0, i64::MAX as u64, u64::MAX],
        256 => [i64::MAX as u64, u64::MAX, u64::MAX, u64::MAX],
        _ => [0, 0, 0, 0],
    }
}

fn u256_add_one(mut x: [u64; 4]) -> [u64; 4] {
    for limb in x.iter_mut().rev() {
        let (next, overflow) = limb.overflowing_add(1);
        *limb = next;
        if !overflow {
            break;
        }
    }
    x
}
