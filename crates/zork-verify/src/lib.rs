//! SMT-LIB2 invariant encoder and sound k-induction Z3 verifier.
//!
//! Consumes `MirModule` / `MirBlock` / `MirValue` directly without intermediate IR bridges:
//! - Uses `QF_LIA` with scalar constants for pure singleton-record contracts.
//! - Upgrades to `QF_AUFLIA` for multi-instance entities/resources and `Dict`/`Map`/`Array` fields.
//! - Supports `old(...)`, linear constant div/mod, sound nonlinear over-approximation in
//!   transitions, bounded reachability (BMC), and sound `k`-induction.

mod encoder;
mod expr;
mod model;
mod solver;

use zork_ir::mir::MirModule;

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum VerifyOutcome {
    Proved,
    Counterexample(String),
    Unknown(String),
    SolverUnavailable,
}

/// Generates an SMT-LIB2 verification query directly from a typed `MirModule`.
pub fn generate_smtlib_from_mir(mir: &MirModule) -> String {
    solver::generate_smtlib_from_mir(mir)
}

/// Verifies all invariants and `ensures` postconditions of a typed `MirModule` using Z3.
pub fn verify_mir_module(mir: &MirModule) -> VerifyOutcome {
    solver::verify_mir_module(mir)
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::collections::{BTreeMap, BTreeSet};
    use zork_ir::mir::*;

    fn p(src: &str) -> MirExpr {
        expr::parse_expr(src).unwrap_or_else(|| panic!("invalid test expr: {src}"))
    }

    fn mk_field(name: &str, ty: MirType, raw_ty: &str, default: Option<&str>) -> MirField {
        let (bits, is_signed) = match ty {
            MirType::Uint(b) => (Some(b), false),
            MirType::Int(b) => (Some(b), true),
            MirType::Amount { bits, .. } => (Some(bits), false),
            _ => (None, false),
        };
        let decimals = match ty {
            MirType::Amount { decimals, .. } => Some(decimals),
            _ => None,
        };
        MirField {
            name: name.into(),
            ty,
            raw_ty: raw_ty.into(),
            decimals,
            default: default.map(p),
            bits,
            is_signed,
            array_len: None,
            key_ty: None,
            val_ty: None,
        }
    }

    fn mk_record(name: &str, is_resource: bool, fields: Vec<MirField>) -> MirRecord {
        MirRecord {
            name: name.into(),
            is_resource,
            fields,
        }
    }

    fn mk_fn(
        name: &str,
        is_action: bool,
        params: Vec<(&str, MirType, bool)>,
        stmts: Vec<MirStmt>,
    ) -> MirFunction {
        MirFunction {
            name: name.into(),
            is_action,
            is_payable: false,
            automated: false,
            automated_interval: None,
            automated_when: None,
            auth_check: None,
            params: params
                .into_iter()
                .map(|(n, t, m)| (n.into(), t, m))
                .collect(),
            ret_ty: MirType::Unit,
            blocks: vec![MirBlock {
                id: 0,
                stmts,
                terminator: MirTerminator::Return(None),
            }],
        }
    }

    fn fv(base: &str, field: &str) -> MirValue {
        MirValue::Field {
            base: base.into(),
            field: field.into(),
        }
    }

    fn loc(name: &str) -> MirValue {
        MirValue::Local(name.into())
    }

    fn iv(raw: &str) -> MirValue {
        MirValue::Int(raw.into())
    }

    fn bin(op: MirBinOp, lhs: MirValue, rhs: MirValue) -> MirValue {
        MirValue::Binary {
            op,
            lhs: Box::new(lhs),
            rhs: Box::new(rhs),
        }
    }

    fn idx(base: MirValue, index: MirValue) -> MirValue {
        MirValue::Index {
            base: Box::new(base),
            index: Box::new(index),
        }
    }

    fn req(cond: MirValue) -> MirStmt {
        MirStmt::Require {
            cond,
            reason: None,
            error: None,
        }
    }

    fn assign(target: MirValue, value: MirValue) -> MirStmt {
        MirStmt::Assign { target, value }
    }

    fn sample_module(inv_cond: &str) -> MirModule {
        MirModule {
            name: "Token".into(),
            version: 1,
            events: vec![],
            errors: vec![],
            singleton_records: BTreeSet::new(),
            record_seeds: BTreeMap::new(),
            init: None,
            functions: vec![],
            metadata: MirMetadata {
                records: vec![mk_record(
                    "State",
                    false,
                    vec![
                        mk_field("supply", MirType::Uint(128), "u128", None),
                        mk_field("debt", MirType::Int(128), "i128", None),
                    ],
                )],
                invariants: vec![MirInvariant {
                    name: "prop".into(),
                    condition: p(inv_cond),
                }],
                ..Default::default()
            },
        }
    }

    #[test]
    fn encodes_invariant_refutation_in_smtlib() {
        let smt = generate_smtlib_from_mir(&sample_module("supply >= 0"));
        assert!(smt.contains("(declare-const state_supply Int)"));
        assert!(smt.contains("(assert (>= state_supply 0))"));
        assert!(smt.contains("(assert (not (>= state_supply 0)))"));
    }

    #[test]
    fn z3_proves_valid_unsigned_invariant() {
        let res = verify_mir_module(&sample_module("supply >= 0"));
        assert_eq!(res, VerifyOutcome::Proved);
    }

    #[test]
    fn z3_proves_div_by_const_invariant() {
        let res = verify_mir_module(&sample_module("supply / 2 >= 0"));
        assert_eq!(res, VerifyOutcome::Proved);
    }

    #[test]
    fn z3_finds_counterexample_for_invalid_invariant() {
        let res = verify_mir_module(&sample_module("debt >= 0"));
        match res {
            VerifyOutcome::Counterexample(msg) => {
                assert!(msg.contains("invariant 'prop'"));
                assert!(msg.contains("state_debt"));
            }
            other => panic!("expected Counterexample, got {other:?}"),
        }
    }

    #[test]
    fn unsupported_invariant_returns_unknown_not_proved() {
        let res = verify_mir_module(&sample_module("supply ^ 2 >= 0"));
        assert!(
            matches!(res, VerifyOutcome::Unknown(ref msg) if msg.contains("prop")),
            "expected Unknown for skipped invariant, got {res:?}"
        );
    }

    #[test]
    fn mixed_valid_and_skipped_invariants_returns_unknown() {
        let mut m = sample_module("supply >= 0");
        m.metadata.invariants.push(MirInvariant {
            name: "unsupported".into(),
            condition: p("supply ^ 2 >= 0"),
        });
        let res = verify_mir_module(&m);
        assert!(
            matches!(res, VerifyOutcome::Unknown(ref msg) if msg.contains("unsupported")),
            "expected Unknown when any invariant is skipped, got {res:?}"
        );
    }

    #[test]
    fn z3_verifies_bool_field_invariants() {
        let mut m = sample_module("!paused || supply >= 0");
        m.metadata.records[0]
            .fields
            .push(mk_field("paused", MirType::Bool, "Bool", None));
        assert_eq!(verify_mir_module(&m), VerifyOutcome::Proved);

        m.metadata.invariants = vec![MirInvariant {
            name: "not_paused".into(),
            condition: p("paused == false"),
        }];
        assert!(matches!(verify_mir_module(&m), VerifyOutcome::Counterexample(_)));
    }

    #[test]
    fn z3_nonlinear_invariant_returns_unknown_not_fake_counterexample() {
        let res = verify_mir_module(&sample_module("supply * debt >= 0"));
        assert!(
            matches!(res, VerifyOutcome::Unknown(_)),
            "expected Unknown for nonlinear QF_LIA query, got {res:?}"
        );
    }

    #[test]
    fn default_value_proves_immutable_field_invariant() {
        let mut m = sample_module("state.fee_bps <= 1000");
        m.metadata.records[0]
            .fields
            .push(mk_field("fee_bps", MirType::Uint(128), "u128", Some("50")));
        assert_eq!(verify_mir_module(&m), VerifyOutcome::Proved);
    }

    #[test]
    fn action_mutation_prevents_false_proof_from_default() {
        let mut m = sample_module("state.fee_bps <= 1000");
        m.metadata.records[0]
            .fields
            .push(mk_field("fee_bps", MirType::Uint(128), "u128", Some("50")));
        m.functions.push(mk_fn(
            "set_fee",
            true,
            vec![
                ("s", MirType::Record("State".into()), true),
                ("new_fee", MirType::Uint(128), false),
            ],
            vec![assign(fv("s", "fee_bps"), loc("new_fee"))],
        ));
        assert!(
            matches!(verify_mir_module(&m), VerifyOutcome::Counterexample(_)),
            "must NOT falsely prove fee_bps <= 1000 when set_fee mutates s.fee_bps"
        );
    }

    #[test]
    fn init_precondition_and_assignment_proves_immutable_invariant() {
        let mut m = sample_module("cfg.limit >= 1");
        m.metadata.records[0]
            .fields
            .push(mk_field("limit", MirType::Uint(128), "u128", Some("1000")));
        m.init = Some(mk_fn(
            "init",
            false,
            vec![
                ("cfg", MirType::Record("State".into()), true),
                ("lim", MirType::Uint(128), false),
            ],
            vec![
                req(bin(MirBinOp::Gt, loc("lim"), iv("0"))),
                assign(fv("cfg", "limit"), loc("lim")),
            ],
        ));
        assert_eq!(verify_mir_module(&m), VerifyOutcome::Proved);
    }

    #[test]
    fn init_assignment_overrides_default_and_finds_counterexample_without_precondition() {
        let mut m = sample_module("cfg.limit >= 1");
        m.metadata.records[0]
            .fields
            .push(mk_field("limit", MirType::Uint(128), "u128", Some("1000")));
        m.init = Some(mk_fn(
            "init",
            false,
            vec![
                ("cfg", MirType::Record("State".into()), true),
                ("lim", MirType::Uint(128), false),
            ],
            vec![assign(fv("cfg", "limit"), loc("lim"))],
        ));
        assert!(
            matches!(verify_mir_module(&m), VerifyOutcome::Counterexample(_)),
            "init overwrites default 1000 with unconstrained lim; must find counterexample lim=0"
        );
    }

    #[test]
    fn init_param_alias_disambiguates_over_other_entity() {
        let mut m = MirModule {
            name: "Dao".into(),
            version: 1,
            events: vec![],
            errors: vec![],
            singleton_records: BTreeSet::new(),
            record_seeds: BTreeMap::new(),
            init: Some(mk_fn(
                "init",
                false,
                vec![
                    ("config", MirType::Record("DaoConfig".into()), true),
                    ("quorum", MirType::Uint(128), false),
                ],
                vec![
                    req(bin(MirBinOp::Gt, loc("quorum"), iv("0"))),
                    assign(fv("config", "quorum"), loc("quorum")),
                ],
            )),
            functions: vec![],
            metadata: MirMetadata {
                records: vec![
                    mk_record(
                        "Config",
                        false,
                        vec![mk_field("quorum", MirType::Uint(128), "u128", None)],
                    ),
                    mk_record(
                        "DaoConfig",
                        false,
                        vec![mk_field("quorum", MirType::Uint(128), "u128", None)],
                    ),
                ],
                invariants: vec![MirInvariant {
                    name: "quorum_positive".into(),
                    condition: p("config.quorum >= 1"),
                }],
                ..Default::default()
            },
        };
        assert_eq!(verify_mir_module(&m), VerifyOutcome::Proved);

        m.functions.push(mk_fn(
            "set_other",
            true,
            vec![("c", MirType::Record("Config".into()), true)],
            vec![assign(fv("c", "quorum"), iv("0"))],
        ));
        assert_eq!(verify_mir_module(&m), VerifyOutcome::Proved);

        m.functions.push(mk_fn(
            "set_dao",
            true,
            vec![("d", MirType::Record("DaoConfig".into()), true)],
            vec![assign(fv("d", "quorum"), iv("0"))],
        ));
        assert!(matches!(verify_mir_module(&m), VerifyOutcome::Counterexample(_)));
    }

    #[test]
    fn contradictory_init_requires_returns_unknown_not_vacuous_proof() {
        let mut m = sample_module("cfg.supply >= 999999");
        m.init = Some(mk_fn(
            "init",
            false,
            vec![
                ("cfg", MirType::Record("State".into()), true),
                ("x", MirType::Uint(128), false),
            ],
            vec![
                req(bin(MirBinOp::Gt, loc("x"), iv("10"))),
                req(bin(MirBinOp::Lt, loc("x"), iv("5"))),
            ],
        ));
        assert!(
            matches!(verify_mir_module(&m), VerifyOutcome::Unknown(ref msg) if msg.contains("unsatisfiable")),
            "contradictory init.requires must return Unknown, not vacuously prove invariant"
        );
    }

    #[test]
    fn init_self_referential_assignment_does_not_vacuously_prove() {
        let mut m = sample_module("cfg.supply == 999999");
        m.init = Some(mk_fn(
            "init",
            false,
            vec![("cfg", MirType::Record("State".into()), true)],
            vec![assign(
                fv("cfg", "supply"),
                bin(MirBinOp::Add, fv("cfg", "supply"), iv("1")),
            )],
        ));
        assert!(
            matches!(verify_mir_module(&m), VerifyOutcome::Counterexample(_)),
            "self-referential init assignment must leave field unconstrained instead of creating UNSAT cycle"
        );
    }

    #[test]
    fn init_sequential_assignments_use_ssa_values() {
        let mut m = sample_module("cfg.limit == 6");
        m.metadata.records[0]
            .fields
            .push(mk_field("limit", MirType::Uint(128), "u128", None));
        m.init = Some(mk_fn(
            "init",
            false,
            vec![("cfg", MirType::Record("State".into()), true)],
            vec![
                assign(fv("cfg", "supply"), iv("5")),
                assign(
                    fv("cfg", "limit"),
                    bin(MirBinOp::Add, fv("cfg", "supply"), iv("1")),
                ),
                assign(fv("cfg", "supply"), iv("10")),
            ],
        ));
        assert_eq!(verify_mir_module(&m), VerifyOutcome::Proved);

        m.metadata.invariants = vec![MirInvariant {
            name: "wrong_limit".into(),
            condition: p("cfg.limit == 11"),
        }];
        assert!(matches!(verify_mir_module(&m), VerifyOutcome::Counterexample(_)));
    }

    #[test]
    fn init_unencodable_override_leaves_field_unconstrained() {
        let mut m = sample_module("cfg.limit == 5");
        m.metadata.records[0]
            .fields
            .push(mk_field("limit", MirType::Uint(128), "u128", Some("5")));
        m.init = Some(mk_fn(
            "init",
            false,
            vec![("cfg", MirType::Record("State".into()), true)],
            vec![
                assign(fv("cfg", "limit"), iv("5")),
                assign(fv("cfg", "limit"), loc("__unknown_expr")),
            ],
        ));
        assert!(matches!(verify_mir_module(&m), VerifyOutcome::Counterexample(_)));
    }

    #[test]
    fn init_requires_on_mutated_field_does_not_falsely_prove() {
        let mut m = sample_module("cfg.supply <= 100");
        m.init = Some(mk_fn(
            "init",
            false,
            vec![("cfg", MirType::Record("State".into()), true)],
            vec![req(bin(MirBinOp::LtEq, fv("cfg", "supply"), iv("100")))],
        ));
        m.functions.push(mk_fn(
            "set_supply",
            true,
            vec![
                ("s", MirType::Record("State".into()), true),
                ("v", MirType::Uint(128), false),
            ],
            vec![assign(fv("s", "supply"), loc("v"))],
        ));
        assert!(
            matches!(verify_mir_module(&m), VerifyOutcome::Counterexample(_)),
            "init.requires on a field mutated by an action must NOT be asserted as a global invariant"
        );
    }

    #[test]
    fn init_mint_invalidates_resource_default() {
        let m = MirModule {
            name: "MintInit".into(),
            version: 1,
            events: vec![],
            errors: vec![],
            singleton_records: BTreeSet::new(),
            record_seeds: BTreeMap::new(),
            init: Some(mk_fn(
                "init",
                false,
                vec![("v", MirType::Record("Vault".into()), true)],
                vec![MirStmt::Mint {
                    amount: iv("100"),
                    to: loc("v"),
                }],
            )),
            functions: vec![],
            metadata: MirMetadata {
                records: vec![mk_record(
                    "Vault",
                    true,
                    vec![mk_field(
                        "amount",
                        MirType::Amount {
                            bits: 128,
                            decimals: 6,
                        },
                        "Amount",
                        Some("0"),
                    )],
                )],
                invariants: vec![MirInvariant {
                    name: "zero_amount".into(),
                    condition: p("vault.amount == 0"),
                }],
                ..Default::default()
            },
        };
        assert!(
            matches!(verify_mir_module(&m), VerifyOutcome::Counterexample(_)),
            "init mint must invalidate the resource amount default"
        );
    }

    #[test]
    fn inductive_action_with_precondition_proves_mutated_invariant() {
        let mut m = sample_module("state.fee_bps <= 1000");
        m.metadata.records[0]
            .fields
            .push(mk_field("fee_bps", MirType::Uint(128), "u128", Some("50")));
        m.functions.push(mk_fn(
            "set_fee",
            true,
            vec![
                ("s", MirType::Record("State".into()), true),
                ("new_fee", MirType::Uint(128), false),
            ],
            vec![
                req(bin(MirBinOp::LtEq, loc("new_fee"), iv("1000"))),
                assign(fv("s", "fee_bps"), loc("new_fee")),
            ],
        ));
        assert_eq!(verify_mir_module(&m), VerifyOutcome::Proved);
    }

    #[test]
    fn inductive_action_with_relative_precondition_proves_increment() {
        let mut m = sample_module("state.fee_bps <= 1000");
        m.metadata.records[0]
            .fields
            .push(mk_field("fee_bps", MirType::Uint(128), "u128", Some("50")));
        m.functions.push(mk_fn(
            "add_fee",
            true,
            vec![
                ("s", MirType::Record("State".into()), true),
                ("delta", MirType::Uint(128), false),
            ],
            vec![
                req(bin(
                    MirBinOp::LtEq,
                    bin(MirBinOp::Add, fv("s", "fee_bps"), loc("delta")),
                    iv("1000"),
                )),
                assign(
                    fv("s", "fee_bps"),
                    bin(MirBinOp::Add, fv("s", "fee_bps"), loc("delta")),
                ),
            ],
        ));
        assert_eq!(verify_mir_module(&m), VerifyOutcome::Proved);
    }

    #[test]
    fn inductive_action_without_precondition_reports_action_name_in_counterexample() {
        let mut m = sample_module("state.fee_bps <= 1000");
        m.metadata.records[0]
            .fields
            .push(mk_field("fee_bps", MirType::Uint(128), "u128", Some("50")));
        m.functions.push(mk_fn(
            "bump_fee",
            true,
            vec![("s", MirType::Record("State".into()), true)],
            vec![assign(
                fv("s", "fee_bps"),
                bin(MirBinOp::Add, fv("s", "fee_bps"), iv("1")),
            )],
        ));
        match verify_mir_module(&m) {
            VerifyOutcome::Counterexample(msg) => {
                assert!(
                    msg.contains("bump_fee"),
                    "expected action name in counterexample: {msg}"
                );
            }
            other => panic!("expected Counterexample, got {other:?}"),
        }
    }

    #[test]
    fn inductive_action_with_unencodable_rhs_havocs_field() {
        let mut m = sample_module("state.fee_bps <= 1000");
        m.metadata.records[0]
            .fields
            .push(mk_field("fee_bps", MirType::Uint(128), "u128", Some("50")));
        m.functions.push(mk_fn(
            "mystery",
            true,
            vec![("s", MirType::Record("State".into()), true)],
            vec![assign(fv("s", "fee_bps"), loc("__unknown_expr"))],
        ));
        assert!(matches!(verify_mir_module(&m), VerifyOutcome::Counterexample(_)));
    }

    #[test]
    fn inductive_action_with_transfer_same_resource_type_havocs() {
        let m = MirModule {
            name: "SameRes".into(),
            version: 1,
            events: vec![],
            errors: vec![],
            singleton_records: BTreeSet::new(),
            record_seeds: BTreeMap::new(),
            init: None,
            functions: vec![mk_fn(
                "xfer",
                true,
                vec![
                    ("a", MirType::Record("Vault".into()), true),
                    ("b", MirType::Record("Vault".into()), true),
                    ("amt", MirType::Uint(128), false),
                ],
                vec![MirStmt::Transfer {
                    amount: loc("amt"),
                    from: loc("a"),
                    to: loc("b"),
                }],
            )],
            metadata: MirMetadata {
                records: vec![mk_record(
                    "Vault",
                    true,
                    vec![mk_field(
                        "amount",
                        MirType::Amount {
                            bits: 128,
                            decimals: 6,
                        },
                        "Amount",
                        Some("100"),
                    )],
                )],
                invariants: vec![MirInvariant {
                    name: "fixed_bal".into(),
                    condition: p("vault.amount == 100"),
                }],
                ..Default::default()
            },
        };
        assert!(
            matches!(verify_mir_module(&m), VerifyOutcome::Counterexample(_)),
            "transfer between two instances of the same resource type with amt>0 violates vault.amount == 100"
        );
    }

    #[test]
    fn init_requires_overwritten_by_init_effect_does_not_falsely_prove() {
        let mut m = sample_module("cfg.supply <= 100");
        m.init = Some(mk_fn(
            "init",
            false,
            vec![("cfg", MirType::Record("State".into()), true)],
            vec![
                req(bin(MirBinOp::LtEq, fv("cfg", "supply"), iv("100"))),
                assign(fv("cfg", "supply"), iv("200")),
            ],
        ));
        assert!(
            matches!(verify_mir_module(&m), VerifyOutcome::Counterexample(_)),
            "init.requires on a field overwritten in init.effects must not mask base-case violation"
        );
    }

    #[test]
    fn inductive_action_multiple_assignments_to_same_field_do_not_drop_later_write() {
        let mut m = sample_module("state.fee_bps <= 1000");
        m.metadata.records[0]
            .fields
            .push(mk_field("fee_bps", MirType::Uint(128), "u128", Some("50")));
        m.functions.push(mk_fn(
            "sneak_fee",
            true,
            vec![("s", MirType::Record("State".into()), true)],
            vec![
                assign(fv("s", "fee_bps"), iv("100")),
                assign(fv("s", "fee_bps"), iv("9999")),
            ],
        ));
        match verify_mir_module(&m) {
            VerifyOutcome::Counterexample(msg) => {
                assert!(
                    msg.contains("sneak_fee"),
                    "expected action name in counterexample: {msg}"
                );
            }
            other => panic!("second write to s.fee_bps=9999 must NOT be dropped! got {other:?}"),
        }
    }

    #[test]
    fn inductive_action_scalar_param_shadowing_bare_field_name_does_not_falsely_prove() {
        let mut m = sample_module("fee_bps <= 1000");
        m.metadata.records[0]
            .fields
            .push(mk_field("fee_bps", MirType::Uint(128), "u128", Some("50")));
        m.functions.push(mk_fn(
            "set_fee",
            true,
            vec![
                ("s", MirType::Record("State".into()), true),
                ("fee_bps", MirType::Uint(128), false),
            ],
            vec![assign(fv("s", "fee_bps"), loc("fee_bps"))],
        ));
        match verify_mir_module(&m) {
            VerifyOutcome::Counterexample(msg) => {
                assert!(
                    msg.contains("set_fee"),
                    "expected action name in counterexample: {msg}"
                );
            }
            other => {
                panic!("scalar param shadowing bare field name must NOT falsely prove! got {other:?}")
            }
        }
    }

    #[test]
    fn typed_integer_suffixes_encode_and_verify_cleanly() {
        assert_eq!(expr::hex_to_decimal_string("0xffu8"), Some("255".into()));
        assert_eq!(expr::hex_to_decimal_string("0x1_00u16"), Some("256".into()));
        assert_eq!(expr::hex_to_decimal_string("0xu8"), None);
        assert_eq!(expr::hex_to_decimal_string("0xffu9"), None);
        assert!(expr::parse_expr("1u8 + 0xffu8 <= 256u16").is_some());
        assert!(expr::parse_expr("1_000u64 >= 0u64").is_some());
        assert!(expr::parse_expr("x >= -5i32").is_some());
        assert!(expr::parse_expr("1u9 + 2").is_none());
        assert!(expr::parse_expr("0xu8").is_none());

        let mut m = sample_module("state.fee_bps <= 1000u64");
        m.metadata.records[0]
            .fields
            .push(mk_field("fee_bps", MirType::Uint(64), "u64", Some("50u64")));
        m.functions.push(mk_fn(
            "set_fee",
            true,
            vec![
                ("s", MirType::Record("State".into()), true),
                ("new_fee", MirType::Uint(64), false),
            ],
            vec![
                req(bin(MirBinOp::LtEq, loc("new_fee"), iv("0xffu8"))),
                assign(
                    fv("s", "fee_bps"),
                    bin(MirBinOp::Add, loc("new_fee"), iv("1u8")),
                ),
            ],
        ));
        assert_eq!(verify_mir_module(&m), VerifyOutcome::Proved);
    }

    #[test]
    fn nested_dict_unsigned_value_bounds_prevent_spurious_counterexample() {
        let m = MirModule {
            name: "NestedDictPool".into(),
            version: 1,
            events: vec![],
            errors: vec![],
            singleton_records: BTreeSet::new(),
            record_seeds: BTreeMap::new(),
            init: Some(mk_fn(
                "init",
                false,
                vec![("pool", MirType::Record("Pool".into()), true)],
                vec![assign(fv("pool", "total_payouts"), iv("0"))],
            )),
            functions: vec![mk_fn(
                "settle",
                true,
                vec![
                    ("pool", MirType::Record("Pool".into()), true),
                    ("holder", MirType::Address, false),
                    ("policy_id", MirType::Uint(64), false),
                ],
                vec![
                    req(bin(MirBinOp::NotEq, loc("holder"), iv("0"))),
                    assign(
                        loc("cov"),
                        idx(idx(fv("pool", "coverage"), loc("holder")), loc("policy_id")),
                    ),
                    assign(
                        fv("pool", "total_payouts"),
                        bin(MirBinOp::Add, fv("pool", "total_payouts"), loc("cov")),
                    ),
                ],
            )],
            metadata: MirMetadata {
                records: vec![mk_record(
                    "Pool",
                    false,
                    vec![
                        mk_field("total_payouts", MirType::Uint(128), "u128", Some("0")),
                        mk_field(
                            "coverage",
                            MirType::Map {
                                key: Box::new(MirType::Address),
                                value: Box::new(MirType::Map {
                                    key: Box::new(MirType::Uint(64)),
                                    value: Box::new(MirType::Uint(128)),
                                }),
                            },
                            "Dict<Address, Dict<u64, u128>>",
                            None,
                        ),
                    ],
                )],
                invariants: vec![MirInvariant {
                    name: "payouts_non_negative".into(),
                    condition: p("pool.total_payouts >= 0"),
                }],
                ..Default::default()
            },
        };
        assert_eq!(verify_mir_module(&m), VerifyOutcome::Proved);
    }

    #[test]
    fn nested_dict_write_negative_then_read_is_not_falsely_proved() {
        let m = MirModule {
            name: "NestedDictUnsoundWrite".into(),
            version: 1,
            events: vec![],
            errors: vec![],
            singleton_records: BTreeSet::new(),
            record_seeds: BTreeMap::new(),
            init: Some(mk_fn(
                "init",
                false,
                vec![("pool", MirType::Record("Pool".into()), true)],
                vec![assign(fv("pool", "total_payouts"), iv("0"))],
            )),
            functions: vec![mk_fn(
                "corrupt",
                true,
                vec![
                    ("pool", MirType::Record("Pool".into()), true),
                    ("holder", MirType::Address, false),
                    ("policy_id", MirType::Uint(64), false),
                ],
                vec![
                    req(bin(MirBinOp::NotEq, loc("holder"), iv("0"))),
                    assign(
                        idx(idx(fv("pool", "coverage"), loc("holder")), loc("policy_id")),
                        iv("-2"),
                    ),
                    assign(
                        loc("cov"),
                        idx(idx(fv("pool", "coverage"), loc("holder")), loc("policy_id")),
                    ),
                    assign(
                        fv("pool", "total_payouts"),
                        bin(MirBinOp::Add, fv("pool", "total_payouts"), loc("cov")),
                    ),
                ],
            )],
            metadata: MirMetadata {
                records: vec![mk_record(
                    "Pool",
                    false,
                    vec![
                        mk_field("total_payouts", MirType::Int(64), "i64", Some("0")),
                        mk_field(
                            "coverage",
                            MirType::Map {
                                key: Box::new(MirType::Address),
                                value: Box::new(MirType::Map {
                                    key: Box::new(MirType::Uint(64)),
                                    value: Box::new(MirType::Int(64)),
                                }),
                            },
                            "Dict<Address, Dict<u64, i64>>",
                            None,
                        ),
                    ],
                )],
                invariants: vec![MirInvariant {
                    name: "payouts_non_negative".into(),
                    condition: p("pool.total_payouts >= 0"),
                }],
                ..Default::default()
            },
        };
        let outcome = verify_mir_module(&m);
        assert!(
            matches!(outcome, VerifyOutcome::Counterexample { .. }),
            "writing -2 into nested i64 dict and reading it back must NOT be falsely proved, got: {outcome:?}"
        );
    }

    #[test]
    fn nested_dict_signed_value_bounds_in_precondition_and_effect() {
        let m = MirModule {
            name: "NestedSignedDict".into(),
            version: 1,
            events: vec![],
            errors: vec![],
            singleton_records: BTreeSet::new(),
            record_seeds: BTreeMap::new(),
            init: Some(mk_fn(
                "init",
                false,
                vec![("l", MirType::Record("Ledger".into()), true)],
                vec![assign(fv("l", "delta"), iv("0"))],
            )),
            functions: vec![mk_fn(
                "record",
                true,
                vec![
                    ("l", MirType::Record("Ledger".into()), true),
                    ("node", MirType::Address, false),
                    ("seq", MirType::Uint(64), false),
                ],
                vec![
                    req(bin(
                        MirBinOp::GtEq,
                        idx(idx(fv("l", "readings"), loc("node")), loc("seq")),
                        iv("0"),
                    )),
                    assign(
                        loc("r"),
                        idx(idx(fv("l", "readings"), loc("node")), loc("seq")),
                    ),
                    assign(fv("l", "delta"), loc("r")),
                ],
            )],
            metadata: MirMetadata {
                records: vec![mk_record(
                    "Ledger",
                    false,
                    vec![
                        mk_field("delta", MirType::Int(64), "i64", Some("0")),
                        mk_field(
                            "readings",
                            MirType::Map {
                                key: Box::new(MirType::Address),
                                value: Box::new(MirType::Map {
                                    key: Box::new(MirType::Uint(64)),
                                    value: Box::new(MirType::Int(64)),
                                }),
                            },
                            "Dict<Address, Dict<u64, i64>>",
                            None,
                        ),
                    ],
                )],
                invariants: vec![MirInvariant {
                    name: "delta_non_negative".into(),
                    condition: p("l.delta >= 0"),
                }],
                ..Default::default()
            },
        };
        assert_eq!(verify_mir_module(&m), VerifyOutcome::Proved);
    }

    #[test]
    fn from_mir_value_converts_bitwise_and_logical_ops() {
        use zork_ir::mir::{MirBinOp, MirValue};
        let v = MirValue::Binary {
            op: MirBinOp::BitAnd,
            lhs: Box::new(MirValue::BitNot {
                inner: Box::new(MirValue::Local("x".into())),
                ty: None,
            }),
            rhs: Box::new(MirValue::Binary {
                op: MirBinOp::Shl,
                lhs: Box::new(MirValue::Int("1u64".into())),
                rhs: Box::new(MirValue::Int("4".into())),
            }),
        };
        let ast = expr::from_mir_value(&v);
        assert!(matches!(
            ast,
            expr::ExprAst::Binary {
                op: expr::BinOp::BitAnd,
                ..
            }
        ));
    }

    #[test]
    fn verify_mir_module_proves_branch_and_bitwise_overapprox() {
        use std::collections::{BTreeMap, BTreeSet};
        use zork_ir::mir::*;

        let mir = MirModule {
            name: "MirBitwise".into(),
            version: 1,
            events: vec![],
            errors: vec![],
            singleton_records: BTreeSet::from(["State".to_string()]),
            record_seeds: BTreeMap::new(),
            init: Some(MirFunction {
                name: "init".into(),
                is_action: false,
                is_payable: false,
                automated: false,
                automated_interval: None,
                automated_when: None,
                auth_check: None,
                params: vec![],
                ret_ty: MirType::Unit,
                blocks: vec![MirBlock {
                    id: 0,
                    stmts: vec![MirStmt::Assign {
                        target: MirValue::Field {
                            base: "State".into(),
                            field: "flags".into(),
                        },
                        value: MirValue::Int("0u64".into()),
                    }],
                    terminator: MirTerminator::Return(None),
                }],
            }),
            functions: vec![MirFunction {
                name: "set_flag".into(),
                is_action: true,
                is_payable: false,
                automated: false,
                automated_interval: None,
                automated_when: None,
                auth_check: None,
                params: vec![("mask".into(), MirType::Uint(64), false)],
                ret_ty: MirType::Unit,
                blocks: vec![
                    MirBlock {
                        id: 0,
                        stmts: vec![],
                        terminator: MirTerminator::Branch {
                            cond: MirValue::Binary {
                                op: MirBinOp::Gt,
                                lhs: Box::new(MirValue::Local("mask".into())),
                                rhs: Box::new(MirValue::Int("0u64".into())),
                            },
                            then_bb: 1,
                            else_bb: 2,
                        },
                    },
                    MirBlock {
                        id: 1,
                        stmts: vec![MirStmt::Assign {
                            target: MirValue::Field {
                                base: "State".into(),
                                field: "flags".into(),
                            },
                            value: MirValue::Binary {
                                op: MirBinOp::BitOr,
                                lhs: Box::new(MirValue::Field {
                                    base: "State".into(),
                                    field: "flags".into(),
                                }),
                                rhs: Box::new(MirValue::Local("mask".into())),
                            },
                        }],
                        terminator: MirTerminator::Jump(2),
                    },
                    MirBlock {
                        id: 2,
                        stmts: vec![],
                        terminator: MirTerminator::Return(None),
                    },
                ],
            }],
            metadata: MirMetadata {
                records: vec![MirRecord {
                    name: "State".into(),
                    is_resource: false,
                    fields: vec![MirField {
                        name: "flags".into(),
                        ty: MirType::Uint(64),
                        raw_ty: "u64".into(),
                        decimals: None,
                        default: Some(p("0")),
                        bits: Some(64),
                        is_signed: false,
                        array_len: None,
                        key_ty: None,
                        val_ty: None,
                    }],
                }],
                invariants: vec![MirInvariant {
                    name: "flags_non_neg".into(),
                    condition: p("State.flags >= 0"),
                }],
                ..Default::default()
            },
        };

        let smt = generate_smtlib_from_mir(&mir);
        assert!(smt.contains("(declare-const state_flags Int)"));
        assert!(smt.contains("__bit_op"));
        assert_eq!(verify_mir_module(&mir), VerifyOutcome::Proved);
    }

    #[test]
    fn verify_mir_module_refutes_broken_invariant_in_branch() {
        use std::collections::{BTreeMap, BTreeSet};
        use zork_ir::mir::*;

        let mir = MirModule {
            name: "MirBadMatch".into(),
            version: 1,
            events: vec![],
            errors: vec![],
            singleton_records: BTreeSet::from(["State".to_string()]),
            record_seeds: BTreeMap::new(),
            init: None,
            functions: vec![MirFunction {
                name: "step".into(),
                is_action: true,
                is_payable: false,
                automated: false,
                automated_interval: None,
                automated_when: None,
                auth_check: None,
                params: vec![("sel".into(), MirType::Uint(8), false)],
                ret_ty: MirType::Unit,
                blocks: vec![
                    MirBlock {
                        id: 0,
                        stmts: vec![],
                        terminator: MirTerminator::Branch {
                            cond: MirValue::Binary {
                                op: MirBinOp::Eq,
                                lhs: Box::new(MirValue::Local("sel".into())),
                                rhs: Box::new(MirValue::Int("1".into())),
                            },
                            then_bb: 1,
                            else_bb: 2,
                        },
                    },
                    MirBlock {
                        id: 1,
                        stmts: vec![MirStmt::Assign {
                            target: MirValue::Field {
                                base: "State".into(),
                                field: "val".into(),
                            },
                            value: MirValue::Int("200".into()),
                        }],
                        terminator: MirTerminator::Return(None),
                    },
                    MirBlock {
                        id: 2,
                        stmts: vec![],
                        terminator: MirTerminator::Return(None),
                    },
                ],
            }],
            metadata: MirMetadata {
                records: vec![MirRecord {
                    name: "State".into(),
                    is_resource: false,
                    fields: vec![MirField {
                        name: "val".into(),
                        ty: MirType::Uint(64),
                        raw_ty: "u64".into(),
                        decimals: None,
                        default: Some(p("0")),
                        bits: Some(64),
                        is_signed: false,
                        array_len: None,
                        key_ty: None,
                        val_ty: None,
                    }],
                }],
                invariants: vec![MirInvariant {
                    name: "bounded".into(),
                    condition: p("State.val <= 100"),
                }],
                ..Default::default()
            },
        };

        assert!(matches!(
            verify_mir_module(&mir),
            VerifyOutcome::Counterexample(_)
        ));
    }

    #[test]
    fn verify_mir_module_merges_branch_assigned_locals_and_inline_ret() {
        use std::collections::{BTreeMap, BTreeSet};
        use zork_ir::mir::*;

        let mir = MirModule {
            name: "MirBranchMerge".into(),
            version: 1,
            events: vec![],
            errors: vec![],
            singleton_records: BTreeSet::from(["State".to_string()]),
            record_seeds: BTreeMap::new(),
            init: None,
            functions: vec![MirFunction {
                name: "apply".into(),
                is_action: true,
                is_payable: false,
                automated: false,
                automated_interval: None,
                automated_when: None,
                auth_check: None,
                params: vec![("amount".into(), MirType::Uint(64), false)],
                ret_ty: MirType::Unit,
                blocks: vec![
                    MirBlock {
                        id: 0,
                        stmts: vec![MirStmt::Require {
                            cond: MirValue::Binary {
                                op: MirBinOp::LtEq,
                                lhs: Box::new(MirValue::Local("amount".into())),
                                rhs: Box::new(MirValue::Int("100".into())),
                            },
                            reason: None,
                            error: None,
                        }],
                        terminator: MirTerminator::Branch {
                            cond: MirValue::Binary {
                                op: MirBinOp::GtEq,
                                lhs: Box::new(MirValue::Local("amount".into())),
                                rhs: Box::new(MirValue::Int("50".into())),
                            },
                            then_bb: 1,
                            else_bb: 2,
                        },
                    },
                    MirBlock {
                        id: 1,
                        stmts: vec![MirStmt::Assign {
                            target: MirValue::Local("__tmp_h0_ret".into()),
                            value: MirValue::Int("10".into()),
                        }],
                        terminator: MirTerminator::Jump(3),
                    },
                    MirBlock {
                        id: 2,
                        stmts: vec![MirStmt::Assign {
                            target: MirValue::Local("__tmp_h0_ret".into()),
                            value: MirValue::Int("5".into()),
                        }],
                        terminator: MirTerminator::Jump(3),
                    },
                    MirBlock {
                        id: 3,
                        stmts: vec![MirStmt::Assign {
                            target: MirValue::Field {
                                base: "State".into(),
                                field: "fee".into(),
                            },
                            value: MirValue::Local("__tmp_h0_ret".into()),
                        }],
                        terminator: MirTerminator::Return(None),
                    },
                ],
            }],
            metadata: MirMetadata {
                records: vec![MirRecord {
                    name: "State".into(),
                    is_resource: false,
                    fields: vec![MirField {
                        name: "fee".into(),
                        ty: MirType::Uint(64),
                        raw_ty: "u64".into(),
                        decimals: None,
                        default: Some(p("0")),
                        bits: Some(64),
                        is_signed: false,
                        array_len: None,
                        key_ty: None,
                        val_ty: None,
                    }],
                }],
                invariants: vec![MirInvariant {
                    name: "fee_bounded".into(),
                    condition: p("State.fee <= 10"),
                }],
                ..Default::default()
            },
        };

        assert_eq!(verify_mir_module(&mir), VerifyOutcome::Proved);
    }

    #[test]
    fn verify_mir_module_materializes_tmp_before_storage_mutation() {
        use std::collections::{BTreeMap, BTreeSet};
        use zork_ir::mir::*;

        let mir = MirModule {
            name: "MirTmpMaterialize".into(),
            version: 1,
            events: vec![],
            errors: vec![],
            singleton_records: BTreeSet::from(["State".to_string()]),
            record_seeds: BTreeMap::new(),
            init: None,
            functions: vec![MirFunction {
                name: "snapshot_and_zero".into(),
                is_action: true,
                is_payable: false,
                automated: false,
                automated_interval: None,
                automated_when: None,
                auth_check: None,
                params: vec![],
                ret_ty: MirType::Unit,
                blocks: vec![MirBlock {
                    id: 0,
                    stmts: vec![
                        MirStmt::Assign {
                            target: MirValue::Local("__tmp_0".into()),
                            value: MirValue::Field {
                                base: "State".into(),
                                field: "val".into(),
                            },
                        },
                        MirStmt::Assign {
                            target: MirValue::Field {
                                base: "State".into(),
                                field: "val".into(),
                            },
                            value: MirValue::Int("0".into()),
                        },
                        MirStmt::Assign {
                            target: MirValue::Field {
                                base: "State".into(),
                                field: "saved".into(),
                            },
                            value: MirValue::Local("__tmp_0".into()),
                        },
                    ],
                    terminator: MirTerminator::Return(None),
                }],
            }],
            metadata: MirMetadata {
                records: vec![MirRecord {
                    name: "State".into(),
                    is_resource: false,
                    fields: vec![
                        MirField {
                            name: "val".into(),
                            ty: MirType::Uint(64),
                            raw_ty: "u64".into(),
                            decimals: None,
                            default: Some(p("0")),
                            bits: Some(64),
                            is_signed: false,
                            array_len: None,
                            key_ty: None,
                            val_ty: None,
                        },
                        MirField {
                            name: "saved".into(),
                            ty: MirType::Uint(64),
                            raw_ty: "u64".into(),
                            decimals: None,
                            default: Some(p("0")),
                            bits: Some(64),
                            is_signed: false,
                            array_len: None,
                            key_ty: None,
                            val_ty: None,
                        },
                    ],
                }],
                action_ensures: BTreeMap::from([(
                    "snapshot_and_zero".to_string(),
                    vec![p("State.saved == old(State.val)")],
                )]),
                ..Default::default()
            },
        };

        assert_eq!(verify_mir_module(&mir), VerifyOutcome::Proved);
    }

    #[test]
    fn from_mir_value_normalizes_neg_hex_and_underscores() {
        let mir = MirModule {
            name: "IntLitNorm".into(),
            version: 1,
            events: vec![],
            errors: vec![],
            singleton_records: BTreeSet::new(),
            record_seeds: BTreeMap::new(),
            init: Some(mk_fn(
                "init",
                false,
                vec![("s", MirType::Record("State".into()), true)],
                vec![assign(fv("s", "balance"), iv("1_000_000"))],
            )),
            functions: vec![
                mk_fn(
                    "neg_hex",
                    true,
                    vec![("s", MirType::Record("State".into()), true)],
                    vec![assign(fv("s", "balance"), iv("-0x10"))],
                ),
                mk_fn(
                    "pos_hex_under",
                    true,
                    vec![("s", MirType::Record("State".into()), true)],
                    vec![assign(fv("s", "balance"), iv("0x1_0u64"))],
                ),
            ],
            metadata: MirMetadata {
                records: vec![mk_record(
                    "State",
                    false,
                    vec![mk_field("balance", MirType::Int(128), "i128", Some("0"))],
                )],
                invariants: vec![MirInvariant {
                    name: "bounded".into(),
                    condition: p("state.balance >= -100 && state.balance <= 2000000"),
                }],
                ..Default::default()
            },
        };

        assert_eq!(verify_mir_module(&mir), VerifyOutcome::Proved);
    }
}
