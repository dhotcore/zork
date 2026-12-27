use zork_checker::check_program;
use zork_checker::lower_mir::lower_contract_to_mir;
use zork_syntax::parse_source;

#[test]
fn accepts_valid_examples() {
    for src in [
        include_str!("../../../examples/token.zork"),
        include_str!("../../../examples/escrow.zork"),
        include_str!("../../../examples/vault.zork"),
    ] {
        let prog = parse_source(src).expect("example should parse");
        check_program(&prog).expect("example should pass checker");
    }
}

#[test]
fn rejects_missing_by_clause() {
    let src = r#"
contract NoAuth
  action ping()
    does
      return
"#;
    let prog = parse_source(src).unwrap();
    let errs = check_program(&prog).unwrap_err();
    assert!(errs.iter().any(|e| e.code == "E0201"), "expected E0201, got {errs:?}");
}

#[test]
fn rejects_cei_reentrancy_violation() {
    let src = r#"
contract Reentrant
  entity Pool
    total: u128 = 0
  resource Vault
    owner: Address
    amount: u128
  action bad(pool: mut Pool, v: mut Vault, amt: u128)
    by caller
    does
      transfer amt from v to caller
      pool.total = pool.total - amt
"#;
    let prog = parse_source(src).unwrap();
    let errs = check_program(&prog).unwrap_err();
    assert!(errs.iter().any(|e| e.code == "E0202"), "expected E0202, got {errs:?}");
}

#[test]
fn rejects_double_destroy_of_linear_resource() {
    let src = r#"
contract DoubleDestroy
  resource Ticket
    owner: Address
  action burn_twice(t: mut Ticket)
    by caller
    does
      destroy t
      destroy t
"#;
    let prog = parse_source(src).unwrap();
    let errs = check_program(&prog).unwrap_err();
    assert!(errs.iter().any(|e| e.code == "E0203"), "expected E0203, got {errs:?}");
}

#[test]
fn rejects_mismatched_token_decimals() {
    let src = r#"
contract UnitMismatch
  entity Pool
    usdc: Amount<u128, decimals: 6>
    eth: Amount<u128, decimals: 18>
  action bad(pool: mut Pool)
    by anyone
    does
      pool.usdc = pool.eth
"#;
    let prog = parse_source(src).unwrap();
    let errs = check_program(&prog).unwrap_err();
    assert!(errs.iter().any(|e| e.code == "E0204"), "expected E0204, got {errs:?}");
}

#[test]
fn lowers_vault_contract_to_mir() {
    let prog = parse_source(include_str!("../../../examples/vault.zork")).unwrap();
    let mir = lower_contract_to_mir(&prog.contracts[0]);
    assert_eq!(mir.name, "Vault");
    assert_eq!(mir.functions.len(), 2);
    assert_eq!(mir.functions[0].name, "deposit");
    assert_eq!(mir.functions[1].name, "withdraw");
}

#[test]
fn rejects_mutating_immutable_param() {
    let src = r#"
contract ImmutErr
  entity Pool
    total: u128 = 0
  action bad(pool: Pool)
    by anyone
    does
      pool.total = 1
"#;
    let prog = parse_source(src).unwrap();
    let errs = check_program(&prog).unwrap_err();
    assert!(errs.iter().any(|e| e.code == "E0205"), "expected E0205, got {errs:?}");
}

#[test]
fn rejects_impure_view() {
    let src = r#"
contract ImpureView
  entity Pool
    total: u128 = 0
  view bad(pool: mut Pool) -> u128
    pool.total = 1
    return pool.total
"#;
    let prog = parse_source(src).unwrap();
    let errs = check_program(&prog).unwrap_err();
    assert!(errs.iter().any(|e| e.code == "E0206"), "expected E0206, got {errs:?}");
}

#[test]
fn rejects_division_by_zero() {
    let src = r#"
contract DivZero
  entity Pool
    total: u128 = 0
  action bad(pool: mut Pool, x: u128)
    by caller
    does
      pool.total = x / 0
"#;
    let prog = parse_source(src).unwrap();
    let errs = check_program(&prog).unwrap_err();
    assert!(errs.iter().any(|e| e.code == "E0207"), "expected E0207, got {errs:?}");
}

#[test]
fn rejects_self_transfer_double_spend() {
    let src = r#"
contract SelfTransfer
  resource Vault
    owner: Address
    amount: u128
  action bad(v: mut Vault, amt: u128)
    by v.owner
    does
      transfer amt from v to v
"#;
    let prog = parse_source(src).unwrap();
    let errs = check_program(&prog).unwrap_err();
    assert!(errs.iter().any(|e| e.code == "E0208"), "expected E0208, got {errs:?}");
}

#[test]
fn rejects_unprotected_mint_by_anyone() {
    let src = r#"
contract FreeMint
  resource Token
    owner: Address
    amount: u128
  action free(t: mut Token, amt: u128)
    by anyone
    does
      mint amt to t
"#;
    let prog = parse_source(src).unwrap();
    let errs = check_program(&prog).unwrap_err();
    assert!(errs.iter().any(|e| e.code == "E0209"), "expected E0209, got {errs:?}");
}

#[test]
fn accepts_valid_dict_contract_and_lowers_to_mir() {
    use zork_ir::mir::{MirStmt, MirType, MirValue};
    let src = r#"
contract DictBook
  entity State
    balances: Dict<Address, u128>
    counts: Map<String, u64> = { "init": 1, "ready": 2 }
  action populate(s: mut State, who: Address)
    by caller
    does
      s.balances[who] = 42
      s.counts = { "a": 10, "b": 20 }
"#;
    let prog = parse_source(src).unwrap();
    check_program(&prog).expect("valid dict contract should pass checker");
    let mir = lower_contract_to_mir(&prog.contracts[0]);
    let init = mir.init.expect("entity with dict default should synthesize init");
    assert_eq!(init.blocks[0].stmts.len(), 2, "dict default should expand to 2 index assigns");
    let populate = &mir.functions[0];
    assert!(populate.params.iter().any(|(_, ty, _)| matches!(ty, MirType::Record(_))));
    assert!(populate.blocks[0].stmts.iter().any(|st| matches!(
        st,
        MirStmt::Assign { target: MirValue::Index { .. }, value: MirValue::Int(v) } if v == "10"
    )));
}

#[test]
fn rejects_dict_type_errors() {
    let bad_arity = r#"
contract BadArity
  entity State
    m: Dict<Address>
"#;
    let errs = check_program(&parse_source(bad_arity).unwrap()).unwrap_err();
    assert!(errs.iter().any(|e| e.code == "E0211"), "expected E0211, got {errs:?}");

    let bad_key = r#"
contract BadKey
  entity State
    m: Dict<String, u64> = { "a": 1, 2: 3 }
"#;
    let errs = check_program(&parse_source(bad_key).unwrap()).unwrap_err();
    assert!(errs.iter().any(|e| e.code == "E0212"), "expected E0212, got {errs:?}");

    let bad_val = r#"
contract BadVal
  entity State
    m: Dict<String, u64> = { "a": 1, "b": true }
"#;
    let errs = check_program(&parse_source(bad_val).unwrap()).unwrap_err();
    assert!(errs.iter().any(|e| e.code == "E0213"), "expected E0213, got {errs:?}");

    let bad_idx = r#"
contract BadIdx
  entity State
    m: Dict<Address, u128>
  action set(s: mut State)
    by caller
    does
      s.m["wrong"] = 10
"#;
    let errs = check_program(&parse_source(bad_idx).unwrap()).unwrap_err();
    assert!(errs.iter().any(|e| e.code == "E0214"), "expected E0214, got {errs:?}");

    let bad_assign_val = r#"
contract BadAssignVal
  entity State
    m: Dict<Address, u128>
  action set(s: mut State, who: Address)
    by caller
    does
      s.m[who] = "nope"
"#;
    let errs = check_program(&parse_source(bad_assign_val).unwrap()).unwrap_err();
    assert!(errs.iter().any(|e| e.code == "E0215"), "expected E0215, got {errs:?}");
}

#[test]
fn lowers_entity_field_defaults_into_init_with_overrides() {
    use zork_ir::mir::{MirStmt, MirValue};
    let src = r#"
contract Defaulted
  entity Config
    threshold: u64 = 2
    active: Bool = true
    paused: Bool = false
  entity Council
    quorum: u64 = 3
  init(cfg: mut Config)
    does
      cfg.paused = true
  action noop(cfg: Config, c: Council)
    by anyone
    does
      return
"#;
    let prog = parse_source(src).unwrap();
    check_program(&prog).unwrap();
    let mir = lower_contract_to_mir(&prog.contracts[0]);
    let init = mir.init.expect("init must exist");
    let assigns: Vec<(&str, &str, &MirValue)> = init.blocks[0].stmts.iter().filter_map(|s| match s {
        MirStmt::Assign { target: MirValue::Field { base, field }, value } => Some((base.as_str(), field.as_str(), value)),
        _ => None,
    }).collect();
    assert!(assigns.iter().any(|(b, f, v)| *b == "cfg" && *f == "threshold" && **v == MirValue::Int("2".into())));
    assert!(assigns.iter().any(|(b, f, v)| *b == "cfg" && *f == "active" && **v == MirValue::Bool(true)));
    assert!(assigns.iter().any(|(b, f, v)| *b == "Council" && *f == "quorum" && **v == MirValue::Int("3".into())));
    // Last assignment to cfg.paused must be the explicit init override (true)
    let last_paused = assigns.iter().rev().find(|(b, f, _)| *b == "cfg" && *f == "paused").unwrap();
    assert_eq!(*last_paused.2, MirValue::Bool(true));
}

#[test]
fn merges_imported_contracts_without_clobbering_caller() {
    use zork_checker::merge_imported_contracts;
    let lib_src = r#"
contract SharedLib
  const MAX_BPS: u128 = 1000
  entity SharedCfg
    fee: u64 = 50
  event LibEvent(x: u64)
"#;
    let main_src = r#"
contract App
  const MAX_BPS: u128 = 500
  action noop(c: SharedCfg)
    by anyone
    does
      return
"#;
    let lib_prog = parse_source(lib_src).unwrap();
    let mut main_prog = parse_source(main_src).unwrap();
    merge_imported_contracts(&mut main_prog.contracts[0], &lib_prog.contracts);
    let mods = check_program(&main_prog).unwrap();
    let entities: Vec<_> = mods[0].metadata.records.iter().filter(|r| !r.is_resource).collect();
    assert_eq!(entities.len(), 1);
    assert_eq!(entities[0].name, "SharedCfg");
    assert_eq!(mods[0].events.len(), 1);
    assert_eq!(mods[0].events[0].name, "LibEvent");
}

#[test]
fn lowers_resource_custom_balance_field_for_mint_burn_transfer() {
    let src = "\
contract CustomVault
  version 1
  resource Vault
    owner: Address
    funds: Amount<u128, decimals: 6>
  action move_funds(src: mut Vault, dst: mut Vault, amt: Amount<u128, decimals: 6>)
    by src.owner
    requires src.funds >= amt
    does
      mint amt to dst
      burn amt from src
      transfer amt from src to dst
";
    let program = parse_source(src).expect("parse ok");
    let res = check_program(&program);
    assert!(res.is_ok(), "check errors: {:?}", res.err());
    let mir = zork_checker::lower_mir::lower_contract_to_mir(&program.contracts[0]);
    let stmts = &mir.functions[0].blocks[0].stmts;
    assert!(stmts.iter().any(|s| matches!(
        s,
        zork_ir::mir::MirStmt::Mint { to: zork_ir::mir::MirValue::Field { base, field }, .. }
        if base == "dst" && field == "funds"
    )));
    assert!(stmts.iter().any(|s| matches!(
        s,
        zork_ir::mir::MirStmt::Burn { from: zork_ir::mir::MirValue::Field { base, field }, .. }
        if base == "src" && field == "funds"
    )));
    assert!(stmts.iter().any(|s| matches!(
        s,
        zork_ir::mir::MirStmt::Transfer {
            from: zork_ir::mir::MirValue::Field { base: fb, field: ff },
            to: zork_ir::mir::MirValue::Field { base: tb, field: tf },
            ..
        } if fb == "src" && ff == "funds" && tb == "dst" && tf == "funds"
    )));
}

#[test]
fn rejects_event_with_more_than_three_indexed_params() {
    let src = "\
contract TooManyIndexed
  version 1
  event Bad(a: indexed Address, b: indexed Address, c: indexed u64, d: indexed u64)
";
    let program = parse_source(src).expect("parse ok");
    let diags = check_program(&program).expect_err("should reject >3 indexed params");
    assert!(diags.iter().any(|d| d.code == "E0309"));
}

#[test]
fn scopes_dict_fields_and_checks_nested_expr_and_local_keys() {
    // Same field name `data` in two entities with different key types must not collide.
    let ok_src = r#"
contract ScopedDict
  entity A
    data: Dict<Address, u128>
  entity B
    data: Dict<String, u64>
  action update(a: mut A, b: mut B, who: Address)
    by caller
    does
      a.data[who] = 10
      b.data["ok"] = 20
"#;
    let prog = parse_source(ok_src).unwrap();
    check_program(&prog).expect("distinct entity dict fields with same name should not collide");

    // Wrong key type inside RHS expression must produce E0214.
    let rhs_bad = r#"
contract RhsBad
  entity State
    total: u128
    balances: Dict<Address, u128>
  action bad(s: mut State)
    by caller
    does
      s.total = s.balances["not_an_addr"]
"#;
    let errs = check_program(&parse_source(rhs_bad).unwrap()).unwrap_err();
    assert!(errs.iter().any(|d| d.code == "E0214"), "expected E0214 in RHS, got: {errs:?}");

    // Wrong key type via scalar local variable must produce E0214.
    let local_bad = r#"
contract LocalBad
  entity State
    balances: Dict<Address, u128>
  action bad(s: mut State)
    by caller
    does
      let flag = true
      s.balances[flag] = 10
"#;
    let errs = check_program(&parse_source(local_bad).unwrap()).unwrap_err();
    assert!(errs.iter().any(|d| d.code == "E0214"), "expected E0214 for bool local key, got: {errs:?}");

    // Wrong key type inside nested `let` dict literal must produce E0214.
    let nested_bad = r#"
contract NestedLetBad
  action bad()
    by caller
    does
      let d = { "a": { "b": 1 } }
      let x = d["a"][true]
"#;
    let errs = check_program(&parse_source(nested_bad).unwrap()).unwrap_err();
    assert!(errs.iter().any(|d| d.code == "E0214"), "expected E0214 for nested let dict key, got: {errs:?}");

    // Wrong key type inside view body must produce E0214.
    let view_bad = r#"
contract ViewBad
  entity State
    balances: Dict<Address, u128>
  view get(s: State) -> u128
    return s.balances[123]
"#;
    let errs = check_program(&parse_source(view_bad).unwrap()).unwrap_err();
    assert!(errs.iter().any(|d| d.code == "E0214"), "expected E0214 in view, got: {errs:?}");
}

#[test]
fn lowers_views_and_preserves_amount_bit_widths() {
    use zork_ir::mir::MirType;
    let src = r#"
contract ViewAndAmount
  entity State
    balances: Dict<Address, Amount<u64, decimals: 6>>
  view balance_of(s: State, who: Address) -> Amount<u256, decimals: 18>
    return s.balances[who]
"#;
    let prog = parse_source(src).expect("parse failed");
    assert!(check_program(&prog).is_ok());
    let mir = lower_contract_to_mir(&prog.contracts[0]);
    assert_eq!(mir.functions.len(), 1);
    let view = &mir.functions[0];
    assert_eq!(view.name, "balance_of");
    assert!(!view.is_action);
    assert_eq!(view.ret_ty, MirType::Amount { bits: 256, decimals: 18 });
}

#[test]
fn inlines_pure_helper_calls_into_actions_and_views() {
    let src = r#"
contract HelperInline
  version 1
  entity State
    total: u128 = 0
  helper add_one(x: u128) -> u128
    return x + 1
  helper compute_fee(amount: u128, bps: u128) -> u128
    let prod = amount * bps
    let fee = prod / 10000
    return fee
  action charge(st: mut State, amount: u128, bps: u128) -> u128
    by anyone
    does
      let f = compute_fee(amount, bps)
      let bumped = add_one(f)
      st.total = bumped
      return bumped
  view preview_fee(amount: u128, bps: u128) -> u128
    return compute_fee(amount, bps)
"#;
    let prog = parse_source(src).expect("parse ok");
    check_program(&prog).expect("check ok");
    let mir = lower_contract_to_mir(&prog.contracts[0]);
    let charge = mir.functions.iter().find(|f| f.name == "charge").unwrap();
    let stmts = &charge.blocks[0].stmts;
    assert!(
        stmts.iter().any(|s| matches!(
            s,
            zork_ir::mir::MirStmt::CheckedBinOp { op: zork_ir::mir::MirBinOp::Mul, .. }
        )),
        "compute_fee's multiplication must be inlined as CheckedBinOp"
    );
    assert!(
        stmts.iter().any(|s| matches!(
            s,
            zork_ir::mir::MirStmt::CheckedBinOp { op: zork_ir::mir::MirBinOp::Div, .. }
        )),
        "compute_fee's division must be inlined as CheckedBinOp"
    );
    assert!(
        stmts.iter().any(|s| matches!(
            s,
            zork_ir::mir::MirStmt::CheckedBinOp { op: zork_ir::mir::MirBinOp::Add, .. }
        )),
        "add_one's addition must be inlined as CheckedBinOp"
    );
    // Neither action nor view may fall through to placeholder Local("expr")
    let preview = mir.functions.iter().find(|f| f.name == "preview_fee").unwrap();
    assert!(
        !matches!(
            &preview.blocks[0].terminator,
            zork_ir::mir::MirTerminator::Return(Some(zork_ir::mir::MirValue::Local(n))) if n == "expr"
        ),
        "view return helper call must not lower to placeholder 'expr'"
    );
}

#[test]
fn owner_param_shadows_auth_clause_and_inlines_nested_helper_in_assign() {
    let src = r#"
contract ShadowAndNested
  entity Cfg
    admin: Address
    note: u128 = 0
  helper dbl(x: u128) -> u128
    return x * 2
  action set_admin(cfg: mut Cfg, owner: Address)
    by owner
    does
      cfg.admin = owner
  action set_note(cfg: mut Cfg, x: u128)
    by owner
    does
      cfg.note = dbl(x) + 1
"#;
    let program = parse_source(src).expect("parse ok");
    check_program(&program).expect("check ok");
    let mir = zork_checker::lower_mir::lower_contract_to_mir(&program.contracts[0]);
    let set_admin = mir.functions.iter().find(|f| f.name == "set_admin").unwrap();
    assert_eq!(
        set_admin.auth_check,
        Some(zork_ir::mir::MirValue::Local("owner".to_string())),
        "action with `owner` param and `by owner` must auth against the parameter, not deployer"
    );
    let set_note = mir.functions.iter().find(|f| f.name == "set_note").unwrap();
    assert_eq!(
        set_note.auth_check,
        Some(zork_ir::mir::MirValue::Owner),
        "action without `owner` param and `by owner` must auth against deployer MirValue::Owner"
    );
    assert!(
        set_note.blocks[0].stmts.iter().any(|s| matches!(
            s,
            zork_ir::mir::MirStmt::CheckedBinOp { op: zork_ir::mir::MirBinOp::Mul, .. }
        )),
        "nested helper call dbl(x) inside `cfg.note = dbl(x) + 1` must be inlined"
    );
}

#[test]
fn inlines_helper_calls_inside_index_dict_literal_and_field_access() {
    let src = r#"
contract NestedHelpers
  entity Ledger
    scores: Dict<u64, u128>
    note: u128 = 0
  helper add_one(x: u64) -> u64
    return x + 1
  helper scale(v: u128) -> u128
    return v * 2
  helper id_rec(l: Ledger) -> Ledger
    return l
  action test_nested(ledger: mut Ledger, k: u64, v: u128)
    by owner
    does
      ledger.scores[add_one(k)] = scale(v)
      ledger.scores = { add_one(k): scale(v) }
      ledger.note = id_rec(ledger).note
  view read_nested(ledger: Ledger, k: u64) -> u128
    return ledger.scores[add_one(k)]
"#;
    let program = parse_source(src).expect("parse ok");
    check_program(&program).expect("check ok");
    let mir = zork_checker::lower_mir::lower_contract_to_mir(&program.contracts[0]);
    let act = mir.functions.iter().find(|f| f.name == "test_nested").unwrap();
    let add_count = act.blocks[0].stmts.iter().filter(|s| matches!(
        s,
        zork_ir::mir::MirStmt::CheckedBinOp { op: zork_ir::mir::MirBinOp::Add, .. }
    )).count();
    let mul_count = act.blocks[0].stmts.iter().filter(|s| matches!(
        s,
        zork_ir::mir::MirStmt::CheckedBinOp { op: zork_ir::mir::MirBinOp::Mul, .. }
    )).count();
    assert!(add_count >= 2, "expected add_one inlined in index target and dict literal, got {add_count}");
    assert!(mul_count >= 2, "expected scale inlined in assign RHS and dict literal, got {mul_count}");
    let view = mir.functions.iter().find(|f| f.name == "read_nested").unwrap();
    assert!(
        view.blocks[0].stmts.iter().any(|s| matches!(
            s,
            zork_ir::mir::MirStmt::CheckedBinOp { op: zork_ir::mir::MirBinOp::Add, .. }
        )),
        "expected add_one inlined inside view index expression"
    );
}

#[test]
fn checks_branch_join_cei_and_double_destroy() {
    // Mutually exclusive then/else branches must NOT falsely trigger E0202 or E0203
    let valid_src = r#"
contract BranchJoinOk
  entity Pool
    total: u128 = 0
  resource Vault
    owner: Address
    amount: u128
  action branch_ok(pool: mut Pool, v: mut Vault, flag: Bool)
    by caller
    does
      if flag
        transfer 10 from v to caller
      else
        pool.total = pool.total + 1
  action destroy_branch_ok(v: mut Vault, flag: Bool)
    by caller
    does
      if flag
        destroy v
      else
        destroy v
"#;
    let prog = parse_source(valid_src).unwrap();
    check_program(&prog).expect("mutually exclusive branches should pass CEI and double-destroy");

    // Mutation AFTER if where one branch interacted MUST trigger E0202
    let cei_after_if = r#"
contract CeiAfterIf
  entity Pool
    total: u128 = 0
  resource Vault
    owner: Address
    amount: u128
  action bad(pool: mut Pool, v: mut Vault, flag: Bool)
    by caller
    does
      if flag
        transfer 10 from v to caller
      pool.total = 1
"#;
    let errs = check_program(&parse_source(cei_after_if).unwrap()).unwrap_err();
    assert!(errs.iter().any(|e| e.code == "E0202"), "expected E0202 after if, got {errs:?}");

    // Destroy AFTER if where one branch destroyed MUST trigger E0203
    let destroy_after_if = r#"
contract DestroyAfterIf
  resource Ticket
    owner: Address
  action bad(t: mut Ticket, flag: Bool)
    by caller
    does
      if flag
        destroy t
      destroy t
"#;
    let errs = check_program(&parse_source(destroy_after_if).unwrap()).unwrap_err();
    assert!(errs.iter().any(|e| e.code == "E0203"), "expected E0203 after if, got {errs:?}");
}

#[test]
fn scopes_decimals_by_record_and_checks_binary_amount_compat() {
    // Same field name `amount` on two different records with different decimals must NOT collide
    let valid_src = r#"
contract ScopedDecimalsOk
  entity UsdcPool
    amount: Amount<u128, decimals: 6> = 0
  entity EthPool
    amount: Amount<u128, decimals: 18> = 0
  action add_both(u: mut UsdcPool, e: mut EthPool, da: Amount<u128, decimals: 6>, db: Amount<u128, decimals: 18>)
    by anyone
    does
      u.amount = u.amount + da
      e.amount = e.amount + db
"#;
    check_program(&parse_source(valid_src).unwrap()).expect("scoped decimals should not collide");

    // Adding or comparing mismatched decimals must produce E0204
    let mismatch_binop = r#"
contract MismatchBinop
  entity UsdcPool
    amount: Amount<u128, decimals: 6> = 0
  entity EthPool
    amount: Amount<u128, decimals: 18> = 0
  action bad(u: mut UsdcPool, e: EthPool)
    by anyone
    requires u.amount == e.amount
    does
      u.amount = u.amount + e.amount
"#;
    let errs = check_program(&parse_source(mismatch_binop).unwrap()).unwrap_err();
    assert!(errs.iter().any(|e| e.code == "E0204"), "expected E0204, got {errs:?}");
}

#[test]
fn catches_indexed_immut_mutation_impure_view_and_nested_security() {
    let immut_idx = r#"
contract ImmutIdx
  entity State
    balances: Dict<Address, u128>
  action bad(s: State, who: Address)
    by caller
    does
      s.balances[who] = 42
"#;
    let errs = check_program(&parse_source(immut_idx).unwrap()).unwrap_err();
    assert!(errs.iter().any(|e| e.code == "E0205"), "expected E0205, got {errs:?}");

    let impure_nested_view = r#"
contract ImpureNestedView
  entity State
    x: u64 = 0
  view bad(s: mut State, flag: Bool) -> u64
    if flag
      s.x = 1
    return s.x
"#;
    let errs = check_program(&parse_source(impure_nested_view).unwrap()).unwrap_err();
    assert!(errs.iter().any(|e| e.code == "E0206"), "expected E0206, got {errs:?}");

    let div0_in_helper_and_req = r#"
contract Div0Nested
  entity State
    x: u64 = 0
  helper bad_h(a: u64) -> u64
    return a / 0
  action bad(s: mut State, a: u64)
    by anyone
    requires a % 0 == 0
    does
      if a > 0
        s.x = bad_h(a)
"#;
    let errs = check_program(&parse_source(div0_in_helper_and_req).unwrap()).unwrap_err();
    let div0_count = errs.iter().filter(|e| e.code == "E0207").count();
    assert!(div0_count >= 2, "expected multiple E0207 diagnostics, got {errs:?}");

    let self_xfer_if = r#"
contract SelfXferIf
  resource Vault
    owner: Address
    amount: u128
  action bad(v: mut Vault, flag: Bool)
    by anyone
    does
      if flag
        transfer 1 from v to v
        mint 1 to v
"#;
    let errs = check_program(&parse_source(self_xfer_if).unwrap()).unwrap_err();
    assert!(errs.iter().any(|e| e.code == "E0208"), "expected E0208, got {errs:?}");
    assert!(errs.iter().any(|e| e.code == "E0209"), "expected E0209, got {errs:?}");
}

#[test]
fn validates_duplicates_emits_implements_and_for_loops() {
    let dup_src = r#"
contract Dup
  entity Foo
    x: u64
  entity Foo
    y: u64
"#;
    let errs = check_program(&parse_source(dup_src).unwrap()).unwrap_err();
    assert!(errs.iter().any(|e| e.code == "E0217"), "expected E0217, got {errs:?}");

    let bad_emit = r#"
contract BadEmit
  event Ping(x: u64)
  action a()
    by anyone
    does
      return
    emits Ping()
"#;
    let errs = check_program(&parse_source(bad_emit).unwrap()).unwrap_err();
    assert!(errs.iter().any(|e| e.code == "E0218"), "expected E0218, got {errs:?}");

    let bad_iface = r#"
interface IToken
  action mint(amt: u64)
  view total() -> u64

contract MissingImpl implements IToken
  action mint(amt: u64)
    by anyone
    does
      return
"#;
    let errs = check_program(&parse_source(bad_iface).unwrap()).unwrap_err();
    assert!(errs.iter().any(|e| e.code == "E0219"), "expected E0219, got {errs:?}");

    let bad_for = r#"
contract BadFor
  entity S
    items: List<u64>
  action loop_it(s: S)
    by anyone
    does
      for x in s.items
        return
"#;
    let errs = check_program(&parse_source(bad_for).unwrap()).unwrap_err();
    assert!(errs.iter().any(|e| e.code == "E0216"), "expected E0216, got {errs:?}");
}

#[test]
fn lowers_cfg_types_consts_roles_enums_and_signed_ints_to_mir() {
    use zork_ir::mir::{MirBinOp, MirStmt, MirTerminator, MirType, MirValue};

    let src = r#"
contract ProdPatterns
  version 1
  const FEE_BPS: u64 = 250
  role Admin = cfg.admin
  enum State
    Open
    Paused
    Closed
  struct Inner
    val: u32 = 0
  entity Cfg
    admin: Address
    status: State = State.Open
    count: u64 = 0
    delta: i32 = 0
    arr: Array<u64, 4>
    inner: Inner
  helper add_fee(x: u64) -> u64
    return x + FEE_BPS
  action step(cfg: mut Cfg, flag: Bool, neg_in: i32) -> u64
    by Admin
    requires cfg.status == State.Open
    does
      let bumped = add_fee(cfg.count)
      cfg.count = cfg.count + 1
      cfg.delta = -5
      cfg.delta = cfg.delta + neg_in
      cfg.inner.val = 7
      let mut acc = 0
      for item in cfg.arr
        acc = acc + item
      if flag
        cfg.status = State.Paused
        return bumped
      else if cfg.count > 10
        fail "too high"
      else
        return acc
    ensures cfg.count >= old(cfg.count)
"#;
    let prog = parse_source(src).expect("parse ok");
    let mirs = check_program(&prog).expect("check ok");
    let mir = &mirs[0];

    assert_eq!(mir.metadata.consts.len(), 1);
    assert_eq!(mir.metadata.roles.len(), 1);
    assert_eq!(mir.metadata.enums.len(), 1);
    assert!(mir.metadata.action_ensures.get("step").is_some_and(|e| e.len() == 1));

    let step = mir.functions.iter().find(|f| f.name == "step").unwrap();

    // Role Admin substituted into auth_check
    assert_eq!(
        step.auth_check,
        Some(MirValue::Field { base: "cfg".into(), field: "admin".into() })
    );

    // Multi-block CFG (for loop + if / else if / else)
    assert!(step.blocks.len() >= 6, "expected multi-block CFG, got {} blocks", step.blocks.len());
    assert!(step.blocks.iter().any(|b| matches!(b.terminator, MirTerminator::Branch { .. })));
    assert!(step.blocks.iter().any(|b| matches!(b.terminator, MirTerminator::Revert(ref r) if r == "too high")));

    let all_stmts: Vec<&MirStmt> = step.blocks.iter().flat_map(|b| b.stmts.iter()).collect();
    // Const FEE_BPS substituted in CheckedBinOp with exact Uint(64) type (NOT Uint(128))
    assert!(all_stmts.iter().any(|s| matches!(
        s,
        MirStmt::CheckedBinOp {
            op: MirBinOp::Add,
            rhs: MirValue::Int(v),
            ty: MirType::Uint(64),
            ..
        } if v == "250"
    )), "expected FEE_BPS=250 with Uint(64)");

    // Assign binary RHS `cfg.count = cfg.count + 1` lowered via CheckedBinOp with __tmp_ prefix & Uint(64)
    assert!(all_stmts.iter().any(|s| matches!(
        s,
        MirStmt::CheckedBinOp {
            dst,
            op: MirBinOp::Add,
            lhs: MirValue::Field { base, field },
            rhs: MirValue::Int(v),
            ty: MirType::Uint(64),
        } if dst.starts_with("__tmp_") && base == "cfg" && field == "count" && v == "1"
    )), "expected __tmp_ CheckedBinOp for cfg.count + 1");

    // Signed Int(32) arithmetic and folded -5 literal
    assert!(all_stmts.iter().any(|s| matches!(
        s,
        MirStmt::Assign {
            target: MirValue::Field { base, field },
            value: MirValue::Int(v),
        } if base == "cfg" && field == "delta" && v == "-5"
    )), "expected folded -5 literal");
    assert!(all_stmts.iter().any(|s| matches!(
        s,
        MirStmt::CheckedBinOp {
            op: MirBinOp::Add,
            ty: MirType::Int(32),
            ..
        }
    )), "expected Int(32) CheckedBinOp for cfg.delta + neg_in");

    // Enum State.Paused lowered to MirValue::Int("1")
    assert!(all_stmts.iter().any(|s| matches!(
        s,
        MirStmt::Assign {
            target: MirValue::Field { base, field },
            value: MirValue::Int(v),
        } if base == "cfg" && field == "status" && v == "1"
    )), "expected State.Paused -> Int(1)");

    // Nested field access `cfg.inner.val = 7` preserved without collapsing to "expr"
    assert!(all_stmts.iter().any(|s| matches!(
        s,
        MirStmt::Assign {
            target: MirValue::Field { base, field },
            value: MirValue::Int(v),
        } if base == "cfg.inner" && field == "val" && v == "7"
    )), "expected nested field access cfg.inner.val");
}

#[test]
fn rejects_duplicate_singleton_entity_params_and_populates_mir_metadata() {
    let bad_src = r#"
contract BadSingleton
  singleton entity CoreLedger
    balances: Dict<Address, u128>

  action swap_ledgers(a: mut CoreLedger, b: mut CoreLedger, who: Address)
    by anyone
    does
      a.balances[who] = b.balances[who]
"#;
    let bad_prog = parse_source(bad_src).expect("parse ok");
    let errs = check_program(&bad_prog).expect_err("duplicate singleton params must fail");
    assert!(
        errs.iter().any(|d| d.code == "E0220"),
        "expected E0220 diagnostic, got {errs:?}"
    );

    let ok_src = r#"
contract GoodSingleton
  singleton entity Config
    total: u128 = 0

  entity Vault
    balance: u128 = 0

  init(cfg: mut Config)
    does
      cfg.total = 0

  action move_vault(cfg: mut Config, from_v: mut Vault, to_v: mut Vault, amt: u128)
    by anyone
    does
      cfg.total = cfg.total + amt
      from_v.balance = from_v.balance - amt
      to_v.balance = to_v.balance + amt
"#;
    let ok_prog = parse_source(ok_src).expect("parse ok");
    check_program(&ok_prog).expect("multi-param non-singleton entity must remain allowed");
    let mir = zork_checker::lower_mir::lower_contract_to_mir(&ok_prog.contracts[0]);
    assert!(mir.singleton_records.contains("Config"));
    assert!(!mir.singleton_records.contains("Vault"));
}

#[test]
fn checks_and_lowers_typed_integer_suffixes_in_seeds_and_exprs() {
    let src = r#"
contract SuffixedSeeds
  const MAX_STEPS: u64 = 4u64

  entity TypedVault
    seed ["vault", 1u8, 2u16, 3u32, 4u64, 5u128, 6u256]
    val: u64 = 0u64
    delta: i32 = -5i32

  init(v: mut TypedVault)
    does
      v.val = 42u64
      v.delta = -5i32

  action bump(v: mut TypedVault)
    by anyone
    does
      for i in 4u64
        v.val = v.val + 1u64
"#;
    let prog = parse_source(src).expect("parse ok");
    check_program(&prog).expect("check ok");
    let mir = lower_contract_to_mir(&prog.contracts[0]);
    let seeds = mir.record_seeds.get("TypedVault").expect("TypedVault seeds must exist");
    use zork_ir::mir::MirValue;
    assert_eq!(
        seeds,
        &vec![
            MirValue::Str("vault".into()),
            MirValue::Int("1u8".into()),
            MirValue::Int("2u16".into()),
            MirValue::Int("3u32".into()),
            MirValue::Int("4u64".into()),
            MirValue::Int("5u128".into()),
            MirValue::Int("6u256".into()),
        ]
    );
}

#[test]
fn rejects_out_of_range_typed_integer_literals_e0221() {
    let invalid_cases = [
        ("300u8", "u8"),
        ("0x100u8", "u8"),
        ("-1u8", "u8"),
        ("70000u16", "u16"),
        ("128i8", "i8"),
        ("-129i8", "i8"),
    ];
    for (lit, suffix) in invalid_cases {
        let src = format!(
            "contract Oob\n  action f() -> {suffix}\n    by anyone\n    does\n      let x = {lit}\n      return x\n"
        );
        let prog = parse_source(&src).unwrap_or_else(|e| panic!("parse failed for {lit}: {e:?}"));
        let errs = check_program(&prog).expect_err(&format!("expected E0221 for {lit}"));
        assert!(
            errs.iter().any(|d| d.code == "E0221"),
            "expected E0221 for {lit}, got: {errs:?}"
        );
    }

    // Valid boundary literals must pass
    let valid_src = r#"
contract ValidBounds
  const U8_MAX: u8 = 255u8
  const U8_HEX: u8 = 0xffu8
  const I8_MAX: i8 = 127i8
  const I8_MIN: i8 = -128i8
  const I8_MIN_HEX: i8 = -0x80i8
  const U16_MAX: u16 = 65535u16
  const U8_ZERO: u8 = 0u8
  const U256_MAX: u256 = 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffu256
"#;
    let prog = parse_source(valid_src).expect("valid bounds should parse");
    check_program(&prog).expect("valid bounds should pass checker");
}

#[test]
fn decimal_literal_emits_e0222() {
    let src = r#"
contract BadDecimalLit
  entity Cfg
    rate: u64 = 0
  action set_rate(cfg: mut Cfg)
    by caller
    does
      cfg.rate = 1.5
"#;
    let prog = parse_source(src).expect("parse ok");
    let errs = check_program(&prog).expect_err("decimal literal must be rejected");
    assert!(
        errs.iter().any(|d| d.code == "E0222"),
        "expected E0222 for decimal literal, got: {errs:?}"
    );
}

#[test]
fn batch2_old_outside_ensures_rejected_and_warnings_emitted() {
    use zork_checker::check_metadata_warnings;
    use zork_ir::mir::{MirStmt, MirValue};
    let bad_req = r#"
contract BadOldReq
  entity Vault
    bal: u64 = 0
  action inc(v: mut Vault)
    by anyone
    requires v.bal == old(v.bal)
    does
      v.bal = v.bal + 1
"#;
    let prog = parse_source(bad_req).expect("parse ok");
    let errs = check_program(&prog).expect_err("old() in requires must be rejected");
    assert!(
        errs.iter().any(|d| d.code == "E0223"),
        "expected E0223 for old() in requires, got: {errs:?}"
    );

    let bad_body = r#"
contract BadOldBody
  entity Vault
    bal: u64 = 0
  action inc(v: mut Vault)
    by anyone
    does
      v.bal = old(v.bal) + 1
"#;
    let prog = parse_source(bad_body).expect("parse ok");
    let errs = check_program(&prog).expect_err("old() in body must be rejected");
    assert!(
        errs.iter().any(|d| d.code == "E0223"),
        "expected E0223 for old() in body, got: {errs:?}"
    );

    let meta_warns = r#"
contract MetaWarn
  upgradeable by cfg.owner
  @evm(slot: 0)
  entity Cfg
    owner: Address
    active: Bool = true
    interval: u64 = 60
  resource Ticket
    owner: Address
    id: u64
  error ZeroAmount("amount must be positive")
  error Unauthorized(who: Address)
  action run(cfg: mut Cfg, amt: u64)
    by anyone
    automated every cfg.interval when cfg.active
    does
      create Ticket(owner: caller, id: amt)
    ensures cfg.interval >= old(cfg.interval)
"#;
    let prog = parse_source(meta_warns).expect("parse ok");
    check_program(&prog).expect("metadata warnings must not fail check");
    let warns = check_metadata_warnings(&prog);
    assert!(
        warns.iter().any(|d| d.code == "W0201" && d.severity == zork_diagnostics::Severity::Warning),
        "expected W0201 warning for upgradeable by, got: {warns:?}"
    );
    assert!(
        warns.iter().any(|d| d.code == "W0202" && d.severity == zork_diagnostics::Severity::Warning),
        "expected W0202 warning for @attr decorator, got: {warns:?}"
    );
    assert!(
        warns.iter().any(|d| d.code == "W0203" && d.severity == zork_diagnostics::Severity::Warning),
        "expected W0203 warning for per-record automated when condition, got: {warns:?}"
    );

    // Singleton entity in `automated ... when` must NOT trigger W0203
    let singleton_src = r#"
contract SingletonAuto
  singleton entity Cfg
    interval: u64
    active: Bool
  action tick(cfg: mut Cfg)
    by anyone
    automated every cfg.interval when cfg.active
    does
      return
"#;
    let s_prog = parse_source(singleton_src).expect("parse singleton ok");
    let s_warns = check_metadata_warnings(&s_prog);
    assert!(
        !s_warns.iter().any(|d| d.code == "W0203"),
        "singleton automated when must not emit W0203, got: {s_warns:?}"
    );

    // External call return binding and ETH value forwarding parse + lower cleanly
    let ext_src = r#"
contract ExtCaller
  singleton entity State
    last_bal: u256 = 0
  payable action forward_and_read(vault: Address, token: Address, user: Address) -> u256
    by caller
    does
      call vault::deposit(user) value msg_value
      let bal = call token::balanceOf(user)
      return bal
"#;
    let ext_prog = parse_source(ext_src).expect("parse ext call ok");
    check_program(&ext_prog).expect("check ext call ok");
    let ext_mir = lower_contract_to_mir(&ext_prog.contracts[0]);
    let ext_fn = ext_mir.functions.iter().find(|f| f.name == "forward_and_read").unwrap();
    let ext_stmts: Vec<&MirStmt> = ext_fn.blocks.iter().flat_map(|b| b.stmts.iter()).collect();
    assert!(
        ext_stmts.iter().any(|s| matches!(
            s,
            MirStmt::ExternalCall {
                target,
                ret_dst: None,
                eth_value: Some(MirValue::Local(v)),
                ..
            } if target == "vault::deposit" && v == "msg_value"
        )),
        "expected vault::deposit with eth_value = MsgValue, got: {ext_stmts:?}"
    );
    assert!(
        ext_stmts.iter().any(|s| matches!(
            s,
            MirStmt::ExternalCall {
                target,
                ret_dst: Some(dst),
                eth_value: None,
                ..
            } if target == "token::balanceOf" && dst == "bal"
        )),
        "expected token::balanceOf with ret_dst = Some(bal), got: {ext_stmts:?}"
    );

    let mir = lower_contract_to_mir(&prog.contracts[0]);
    assert_eq!(mir.errors.len(), 2);
    assert_eq!(mir.errors[0].name, "ZeroAmount");
    assert_eq!(mir.errors[0].message.as_deref(), Some("amount must be positive"));
    assert_eq!(mir.errors[1].name, "Unauthorized");
    assert_eq!(mir.errors[1].params.len(), 1);

    let run = mir.functions.iter().find(|f| f.name == "run").unwrap();
    assert_eq!(
        run.automated_when,
        Some(MirValue::Field { base: "cfg".into(), field: "active".into() })
    );
    let stmts: Vec<&MirStmt> = run.blocks.iter().flat_map(|b| b.stmts.iter()).collect();
    assert!(
        stmts.iter().any(|s| matches!(s, MirStmt::Assign { target: MirValue::Field { base, field }, .. } if base == "Ticket" && field == "owner")),
        "expected Ticket.owner initializer assign in MIR"
    );
    assert!(
        stmts.iter().any(|s| matches!(s, MirStmt::Assign { target: MirValue::Field { base, field }, .. } if base == "Ticket" && field == "id")),
        "expected Ticket.id initializer assign in MIR"
    );
}

#[test]
fn rejects_call_in_by_and_automated_clauses_without_expr_fallback() {
    let by_call = r#"
contract ByCall
  helper is_allowed(addr: Address) -> Bool
    return true
  action run()
    by is_allowed(caller)
    does
      let x = 1
"#;
    let prog = parse_source(by_call).expect("parse ok");
    let errs = check_program(&prog).expect_err("by is_allowed(caller) must be rejected");
    assert!(
        errs.iter().any(|d| d.code == "E0224"),
        "expected E0224 for call in by clause, got: {errs:?}"
    );
    // Even direct unchecked lowering must fail closed, never Local("expr").
    let mir = lower_contract_to_mir(&prog.contracts[0]);
    let run = mir.functions.iter().find(|f| f.name == "run").unwrap();
    assert_eq!(run.auth_check, Some(zork_ir::mir::MirValue::Bool(false)));

    let auto_call = r#"
contract AutoCall
  helper is_ready() -> Bool
    return true
  action tick()
    by anyone
    automated every 60 when is_ready()
    does
      let x = 1
"#;
    let prog = parse_source(auto_call).expect("parse ok");
    let errs = check_program(&prog).expect_err("automated when call must be rejected");
    assert!(
        errs.iter().any(|d| d.code == "E0224"),
        "expected E0224 for call in automated when clause, got: {errs:?}"
    );
    let mir = lower_contract_to_mir(&prog.contracts[0]);
    let tick = mir.functions.iter().find(|f| f.name == "tick").unwrap();
    assert_eq!(tick.automated_when, Some(zork_ir::mir::MirValue::Bool(false)));
}

#[test]
fn control_flow_helper_let_rhs_precedes_subst_and_uses_captured_id() {
    use zork_ir::mir::{MirBinOp, MirStmt, MirValue};
    let src = r#"
contract HelperShadow
  entity Counter
    val: u64 = 0
  helper bump(x: u64) -> u64
    if x > 0
      let x = x + 1
      return x
    return 0
  action go(c: mut Counter)
    by anyone
    does
      c.val = bump(c.val)
"#;
    let prog = parse_source(src).expect("parse ok");
    check_program(&prog).expect("check ok");
    let mir = lower_contract_to_mir(&prog.contracts[0]);
    let go = mir.functions.iter().find(|f| f.name == "go").unwrap();
    let stmts: Vec<&MirStmt> = go.blocks.iter().flat_map(|b| b.stmts.iter()).collect();
    // Must compute c.val + 1 (not __tmp_h0_x + 1!).
    let found_good_add = stmts.iter().any(|s| match s {
        MirStmt::CheckedBinOp { dst, op: MirBinOp::Add, lhs, rhs, .. } => {
            dst == "__tmp_h0_x"
                && matches!(lhs, MirValue::Field { base, field } if base == "c" && field == "val")
                && matches!(rhs, MirValue::Int(v) if v == "1")
        }
        _ => false,
    });
    assert!(
        found_good_add,
        "expected `__tmp_h0_x = c.val + 1` in MIR, got: {stmts:?}"
    );
}

#[test]
fn expr_and_stmt_call_value_checked_by_all_passes() {
    // Decimal literal in Expr::Call.value -> E0222
    let dec_src = r#"
contract CallValDec
  action go()
    by anyone
    does
      let r = ext() value 1.5
"#;
    let prog = parse_source(dec_src).expect("parse ok");
    let errs = check_program(&prog).expect_err("Expr::Call value 1.5 must fail");
    assert!(
        errs.iter().any(|d| d.code == "E0222"),
        "expected E0222 for decimal in Expr::Call value, got: {errs:?}"
    );

    // old(...) in Expr::Call.value -> E0223
    let old_src = r#"
contract CallValOld
  entity Vault
    bal: u64 = 0
  action go(v: Vault)
    by anyone
    does
      let r = ext() value old(v.bal)
"#;
    let prog = parse_source(old_src).expect("parse ok");
    let errs = check_program(&prog).expect_err("Expr::Call value old() must fail");
    assert!(
        errs.iter().any(|d| d.code == "E0223"),
        "expected E0223 for old() in Expr::Call value, got: {errs:?}"
    );

    // div-by-zero in Expr::Call.value -> E0207
    let div_src = r#"
contract CallValDiv
  action go()
    by anyone
    does
      let r = ext() value (1 / 0)
"#;
    let prog = parse_source(div_src).expect("parse ok");
    let errs = check_program(&prog).expect_err("Expr::Call value div zero must fail");
    assert!(
        errs.iter().any(|d| d.code == "E0207"),
        "expected E0207 for div-by-zero in Expr::Call value, got: {errs:?}"
    );

    // dict index mismatch in Expr::Call.value -> E0214
    let dict_src = r#"
contract CallValDict
  entity Ledger
    bals: Map<Address, u64>
  action go(l: Ledger)
    by anyone
    does
      let r = ext() value l.bals[123]
"#;
    let prog = parse_source(dict_src).expect("parse ok");
    let errs = check_program(&prog).expect_err("Expr::Call value bad dict index must fail");
    assert!(
        errs.iter().any(|d| d.code == "E0214"),
        "expected E0214 for dict index mismatch in Expr::Call value, got: {errs:?}"
    );

    // decimal unit mismatch in Expr::Call.value -> E0204
    let unit_src = r#"
contract CallValUnit
  action go(a: Amount<u128, decimals: 6>, b: Amount<u128, decimals: 18>)
    by anyone
    does
      let r = ext() value (a + b)
"#;
    let prog = parse_source(unit_src).expect("parse ok");
    let errs = check_program(&prog).expect_err("Expr::Call value unit mismatch must fail");
    assert!(
        errs.iter().any(|d| d.code == "E0204"),
        "expected E0204 for unit mismatch in Expr::Call value, got: {errs:?}"
    );

    // old(...) in Stmt::Call.value -> E0223
    let stmt_old_src = r#"
contract StmtCallValOld
  entity Vault
    bal: u64 = 0
  action go(v: Vault)
    by anyone
    does
      call ext() value old(v.bal)
"#;
    let prog = parse_source(stmt_old_src).expect("parse ok");
    let errs = check_program(&prog).expect_err("Stmt::Call value old() must fail");
    assert!(
        errs.iter().any(|d| d.code == "E0223"),
        "expected E0223 for old() in Stmt::Call value, got: {errs:?}"
    );
}

#[test]
fn e0209_catches_privileged_ops_via_transitive_helpers() {
    let src = r#"
contract HelperMintEscalation
  resource Coin
    balance: u64 = 0
  helper inner_mint(dst: mut Coin, amt: u64)
    mint amt to dst
  helper outer_mint(dst: mut Coin, amt: u64)
    call inner_mint(dst, amt)
  action free_mint(dst: mut Coin, amt: u64)
    by anyone
    does
      call outer_mint(dst, amt)
"#;
    let prog = parse_source(src).expect("parse ok");
    let errs = check_program(&prog).expect_err("by anyone calling minting helper must fail");
    assert!(
        errs.iter().any(|d| d.code == "E0209"),
        "expected E0209 for transitive helper mint under by anyone, got: {errs:?}"
    );
}

#[test]
fn view_rejects_expr_calls_in_all_statement_positions() {
    let cases = [
        ("let r = ext()\n    return r", "let"),
        ("return ext()", "return"),
        ("ext()\n    return 0", "expr"),
        ("if ext()\n      return 1\n    return 0", "if"),
    ];
    for (body, label) in cases {
        let src = format!(
            "contract BadView\n  view bad() -> u64\n    {body}\n"
        );
        let prog = parse_source(&src).expect("parse ok");
        let errs = check_program(&prog)
            .expect_err("Expr::Call in view must be rejected");
        assert!(
            errs.iter().any(|d| d.code == "E0206"),
            "expected E0206 for Expr::Call in view ({label}), got: {errs:?}"
        );
    }

    // Pure local helper in view is allowed, impure local helper is rejected.
    let ok_src = r#"
contract PureHelperView
  helper double(x: u64) -> u64
    return x + x
  view get_double(x: u64) -> u64
    return double(x)
"#;
    let prog = parse_source(ok_src).expect("parse ok");
    check_program(&prog).expect("pure helper call in view should pass");

    let bad_helper_src = r#"
contract ImpureHelperView
  entity State
    val: u64 = 0
  helper bump(s: mut State) -> u64
    s.val = s.val + 1
    return s.val
  view bad(s: State) -> u64
    return bump(s)
"#;
    let prog = parse_source(bad_helper_src).expect("parse ok");
    let errs = check_program(&prog).expect_err("impure helper call in view must be rejected");
    assert!(
        errs.iter().any(|d| d.code == "E0206"),
        "expected E0206 for impure helper call in view, got: {errs:?}"
    );
}

#[test]
fn helper_call_with_value_and_recursion_rejected() {
    let val_src = r#"
contract HelperVal
  helper foo() -> u64
    return 1
  action go()
    by anyone
    does
      let r = foo() value 10
"#;
    let prog = parse_source(val_src).expect("parse ok");
    let errs = check_program(&prog).expect_err("helper call with value must fail");
    assert!(
        errs.iter().any(|d| d.code == "E0225"),
        "expected E0225 for helper call with value, got: {errs:?}"
    );

    let rec_src = r#"
contract HelperRec
  helper a(x: u64) -> u64
    return b(x)
  helper b(x: u64) -> u64
    return a(x)
  action go()
    by anyone
    does
      let r = a(1)
"#;
    let prog = parse_source(rec_src).expect("parse ok");
    let errs = check_program(&prog).expect_err("recursive helper cycle must fail");
    assert!(
        errs.iter().any(|d| d.code == "E0226"),
        "expected E0226 for recursive helper cycle, got: {errs:?}"
    );
}

#[test]
fn stmt_call_inlines_local_helper_in_mir() {
    use zork_ir::mir::MirStmt;
    let src = r#"
contract StmtHelperInline
  entity Counter
    val: u64 = 0
  helper add_one(c: mut Counter)
    c.val = c.val + 1
  action go(c: mut Counter)
    by anyone
    does
      call add_one(c)
"#;
    let prog = parse_source(src).expect("parse ok");
    check_program(&prog).expect("check ok");
    let mir = lower_contract_to_mir(&prog.contracts[0]);
    let go = mir.functions.iter().find(|f| f.name == "go").unwrap();
    let stmts: Vec<&MirStmt> = go.blocks.iter().flat_map(|b| b.stmts.iter()).collect();
    assert!(
        !stmts.iter().any(|s| matches!(s, MirStmt::ExternalCall { target, .. } if target == "add_one")),
        "expected local helper Stmt::Call to be inlined, got: {stmts:?}"
    );
}

#[test]
fn role_and_const_reject_impure_call_clauses() {
    let role_src = r#"
contract RoleCallBypass
  helper is_allowed(a: Address) -> bool
    return true
  role Admin = is_allowed(caller)
  action go()
    by Admin
    does
      return
"#;
    let prog = parse_source(role_src).expect("parse ok");
    let errs = check_program(&prog).expect_err("role calling helper must fail with E0224");
    assert!(
        errs.iter().any(|d| d.code == "E0224"),
        "expected E0224 for call in role declaration, got: {errs:?}"
    );

    let const_src = r#"
contract ConstCallBypass
  helper get_interval() -> u64
    return 60
  const INTERVAL: u64 = get_interval()
  action tick()
    by anyone
    automated every INTERVAL
    does
      return
"#;
    let prog = parse_source(const_src).expect("parse ok");
    let errs = check_program(&prog).expect_err("const calling helper must fail with E0224");
    assert!(
        errs.iter().any(|d| d.code == "E0224"),
        "expected E0224 for call in const declaration, got: {errs:?}"
    );
}

#[test]
fn helper_inline_depth_boundary_8_vs_9() {
    let chain8 = r#"
contract Chain8
  helper h1(x: u64) -> u64
    return h2(x)
  helper h2(x: u64) -> u64
    return h3(x)
  helper h3(x: u64) -> u64
    return h4(x)
  helper h4(x: u64) -> u64
    return h5(x)
  helper h5(x: u64) -> u64
    return h6(x)
  helper h6(x: u64) -> u64
    return h7(x)
  helper h7(x: u64) -> u64
    return h8(x)
  helper h8(x: u64) -> u64
    return x + 1
  action go()
    by anyone
    does
      let r = h1(1)
"#;
    let prog = parse_source(chain8).expect("parse ok");
    check_program(&prog).expect("depth 8 helper chain should be accepted");

    let chain9 = r#"
contract Chain9
  helper h1(x: u64) -> u64
    return h2(x)
  helper h2(x: u64) -> u64
    return h3(x)
  helper h3(x: u64) -> u64
    return h4(x)
  helper h4(x: u64) -> u64
    return h5(x)
  helper h5(x: u64) -> u64
    return h6(x)
  helper h6(x: u64) -> u64
    return h7(x)
  helper h7(x: u64) -> u64
    return h8(x)
  helper h8(x: u64) -> u64
    return h9(x)
  helper h9(x: u64) -> u64
    return x + 1
  action go()
    by anyone
    does
      let r = h1(1)
"#;
    let prog = parse_source(chain9).expect("parse ok");
    let errs = check_program(&prog).expect_err("depth 9 helper chain must fail with E0226");
    assert!(
        errs.iter().any(|d| d.code == "E0226"),
        "expected E0226 for depth 9 helper chain, got: {errs:?}"
    );
}

#[test]
fn expr_call_value_privileged_helper_and_view_stmt_call() {
    let priv_in_val = r#"
contract PrivInCallValue
  entity Vault
    supply: Token = 0
  helper sneaky_mint(v: mut Vault) -> u64
    mint 1 to v.supply
    return 1
  action go(v: mut Vault)
    by anyone
    does
      let r = ext() value sneaky_mint(v)
"#;
    let prog = parse_source(priv_in_val).expect("parse ok");
    let errs = check_program(&prog).expect_err("privileged helper in Call.value must fail");
    assert!(
        errs.iter().any(|d| d.code == "E0209"),
        "expected E0209 for privileged helper in Expr::Call value, got: {errs:?}"
    );

    let view_stmt_call = r#"
contract ViewStmtCall
  helper pure_h(x: u64) -> u64
    return x + 1
  view get(x: u64) -> u64
    call pure_h(x)
    return x
"#;
    let prog = parse_source(view_stmt_call).expect("parse ok");
    let errs = check_program(&prog).expect_err("Stmt::Call in view must fail with E0206");
    assert!(
        errs.iter().any(|d| d.code == "E0206"),
        "expected E0206 for Stmt::Call in view, got: {errs:?}"
    );
}

#[test]
fn mir_preserves_structured_custom_errors_and_plain_reverts() {
    use zork_ir::mir::{MirStmt, MirTerminator, MirValue};
    let src = r#"contract ErrorDemo
  version 1

  error ZeroAmount("amount must be positive")
  error InsufficientBalance(available: u64, needed: u64)

  action withdraw(available: u64, needed: u64)
    by anyone
    requires needed > 0 else ZeroAmount
    requires available >= needed else InsufficientBalance(available, needed)
    does
      if needed == 99
        fail InsufficientBalance(available, needed)
      if needed == 100
        fail "legacy plain error"
"#;
    let prog = zork_syntax::parse_source(src).expect("parse ok");
    check_program(&prog).expect("check ok");
    let mir = lower_contract_to_mir(&prog.contracts[0]);
    let fn_withdraw = mir
        .functions
        .iter()
        .find(|f| f.name == "withdraw")
        .expect("withdraw fn");

    let reqs: Vec<_> = fn_withdraw.blocks[0]
        .stmts
        .iter()
        .filter_map(|s| match s {
            MirStmt::Require { reason, error, .. } => Some((reason.clone(), error.clone())),
            _ => None,
        })
        .collect();
    assert_eq!(reqs.len(), 2);
    assert_eq!(reqs[0].0.as_deref(), Some("ZeroAmount"));
    assert_eq!(
        reqs[0].1,
        Some(zork_ir::mir::MirErrorRef {
            name: "ZeroAmount".into(),
            args: vec![],
        })
    );
    assert_eq!(reqs[1].0.as_deref(), Some("InsufficientBalance"));
    assert_eq!(
        reqs[1].1,
        Some(zork_ir::mir::MirErrorRef {
            name: "InsufficientBalance".into(),
            args: vec![MirValue::Local("available".into()), MirValue::Local("needed".into())],
        })
    );

    assert!(fn_withdraw.blocks.iter().any(|b| matches!(
        &b.terminator,
        MirTerminator::RevertError(e)
            if e.name == "InsufficientBalance"
                && e.args == vec![MirValue::Local("available".into()), MirValue::Local("needed".into())]
    )));
    assert!(fn_withdraw.blocks.iter().any(|b| matches!(
        &b.terminator,
        MirTerminator::Revert(msg) if msg == "legacy plain error"
    )));
}

#[test]
fn mir_lazily_evaluates_nontrivial_require_error_args() {
    use zork_ir::mir::{MirBinOp, MirStmt, MirTerminator};
    let src = r#"contract LazyErrDemo
  version 1

  error Deficit(missing: u64)

  action spend(balance: u64, amount: u64)
    by anyone
    requires balance >= amount else Deficit(amount - balance)
    does
      let _x = balance
"#;
    let prog = zork_syntax::parse_source(src).expect("parse ok");
    check_program(&prog).expect("check ok");
    let mir = lower_contract_to_mir(&prog.contracts[0]);
    let fn_spend = mir
        .functions
        .iter()
        .find(|f| f.name == "spend")
        .expect("spend fn");

    // Entry block must branch on the require condition without eagerly evaluating `amount - balance`.
    assert!(
        !fn_spend.blocks[0]
            .stmts
            .iter()
            .any(|s| matches!(s, MirStmt::CheckedBinOp { op: MirBinOp::Sub, .. })),
        "entry block must not eagerly evaluate error arg `amount - balance`: {:?}",
        fn_spend.blocks[0].stmts
    );
    let else_bb = match fn_spend.blocks[0].terminator {
        MirTerminator::Branch { else_bb, .. } => else_bb,
        ref other => panic!("expected Branch terminator for lazy require error, got {other:?}"),
    };
    let err_block = fn_spend
        .blocks
        .iter()
        .find(|b| b.id == else_bb)
        .expect("else block");
    assert!(
        err_block
            .stmts
            .iter()
            .any(|s| matches!(s, MirStmt::CheckedBinOp { op: MirBinOp::Sub, .. })),
        "error arg `amount - balance` must be lowered inside else block: {:?}",
        err_block.stmts
    );
    assert!(
        matches!(&err_block.terminator, MirTerminator::RevertError(e) if e.name == "Deficit"),
        "else block must terminate with RevertError(Deficit), got {:?}",
        err_block.terminator
    );
}

#[test]
fn contextual_keywords_parse_in_expressions() {
    for kw in ["from", "to", "mint", "transfer", "burn", "by"] {
        let src = format!(
            "contract KwExpr\n  view echo() -> u64\n    let {kw} = 1\n    return {kw}\n"
        );
        let prog = parse_source(&src)
            .unwrap_or_else(|e| panic!("failed to parse contextual keyword '{kw}' in expr: {e:?}"));
        check_program(&prog)
            .unwrap_or_else(|e| panic!("failed to check contextual keyword '{kw}' in expr: {e:?}"));
    }
}

#[test]
fn rejects_immutable_let_reassignment_and_mut_shadow() {
    let immut_src = r#"
contract ImmutLet
  action go()
    by anyone
    does
      let x = 1
      x = 2
"#;
    let prog = parse_source(immut_src).expect("parse ok");
    let errs = check_program(&prog).expect_err("reassigning immutable let must fail");
    assert!(
        errs.iter().any(|d| d.code == "E0205" && d.message.contains("immutable local 'x'")),
        "expected E0205 for immutable let reassignment, got: {errs:?}"
    );

    let shadow_src = r#"
contract ShadowMutLet
  action go()
    by anyone
    does
      let mut x = 1
      x = 2
      let x = 3
      x = 4
"#;
    let prog = parse_source(shadow_src).expect("parse ok");
    let errs = check_program(&prog).expect_err("shadowing let mut with immutable let must reject reassignment");
    assert!(
        errs.iter().any(|d| d.code == "E0205" && d.message.contains("immutable local 'x'")),
        "expected E0205 for reassigned shadowed immutable local 'x', got: {errs:?}"
    );

    let mut_ok_src = r#"
contract MutLetOk
  action go()
    by anyone
    does
      let mut x = 1
      x = 2
"#;
    let prog = parse_source(mut_ok_src).expect("parse ok");
    check_program(&prog).expect("reassigning let mut should pass");
}

#[test]
fn rejects_invalid_assignment_lvalue() {
    let src = r#"
contract BadLValue
  action go()
    by anyone
    does
      1 = 2
"#;
    let prog = parse_source(src).expect("parse ok");
    let errs = check_program(&prog).expect_err("1 = 2 must be rejected");
    assert!(
        errs.iter().any(|d| d.code == "E0205" && d.message.contains("invalid assignment target")),
        "expected E0205 for invalid assignment target, got: {errs:?}"
    );
}

#[test]
fn validate_implements_checks_param_types_generics_decimals_and_action_ret_ty() {
    // Mismatched action param type
    let bad_action_param = r#"
interface IToken
  action transfer(to: Address, amount: u64)

contract MyToken implements IToken
  action transfer(to: Address, amount: bool)
    by anyone
    does
      let _x = to
"#;
    let prog = parse_source(bad_action_param).expect("parse ok");
    let errs = check_program(&prog).expect_err("mismatched action param type must fail");
    assert!(
        errs.iter().any(|d| d.code == "E0219" && d.message.contains("parameter 2")),
        "expected E0219 for mismatched action param type, got: {errs:?}"
    );

    // Mismatched view param decimals
    let bad_view_decimals = r#"
interface IPriced
  view quote(amount: Amount<u128, decimals: 6>) -> u64

contract Priced implements IPriced
  view quote(amount: Amount<u128, decimals: 18>) -> u64
    return 1
"#;
    let prog = parse_source(bad_view_decimals).expect("parse ok");
    let errs = check_program(&prog).expect_err("mismatched view param decimals must fail");
    assert!(
        errs.iter().any(|d| d.code == "E0219" && d.message.contains("decimals")),
        "expected E0219 for mismatched view param decimals, got: {errs:?}"
    );

    // Mismatched action ret_ty (expects u64, has none)
    let bad_action_ret_missing = r#"
interface IReturning
  action compute(x: u64) -> u64

contract MissingRet implements IReturning
  action compute(x: u64)
    by anyone
    does
      let _x = x
"#;
    let prog = parse_source(bad_action_ret_missing).expect("parse ok");
    let errs = check_program(&prog).expect_err("missing action ret_ty must fail");
    assert!(
        errs.iter().any(|d| d.code == "E0219" && d.message.contains("no return type")),
        "expected E0219 for missing action ret_ty, got: {errs:?}"
    );

    // Mismatched action ret_ty (wrong type)
    let bad_action_ret_type = r#"
interface IReturning
  action compute(x: u64) -> u64

contract WrongRet implements IReturning
  action compute(x: u64) -> bool
    by anyone
    does
      return true
"#;
    let prog = parse_source(bad_action_ret_type).expect("parse ok");
    let errs = check_program(&prog).expect_err("wrong action ret_ty must fail");
    assert!(
        errs.iter().any(|d| d.code == "E0219" && d.message.contains("returns 'bool'")),
        "expected E0219 for wrong action ret_ty, got: {errs:?}"
    );
}

#[test]
fn scalar_local_does_not_leak_record_fields_when_shadowing() {
    // When `v` (record Vault with balances: Map<Address, u64>) is shadowed by scalar `let v = 1`,
    // `v` must be removed from `env.record_vars` so `v.balances[123]` does NOT falsely resolve
    // to Vault's `Map<Address, u64>` and emit E0214 for key type mismatch.
    let src = r#"
contract ScalarShadow
  entity Vault
    balances: Map<Address, u64>
  entity Other
    val: u64 = 0
  action go(v: mut Vault, who: Address)
    by anyone
    does
      let _y = v.balances[who]
      let v = 1
      let _z = v.balances[123]
"#;
    let prog = parse_source(src).expect("parse ok");
    check_program(&prog).expect("scalar local shadowing Vault must not leak Vault.balances map type");

    // And before shadowing, wrong key type on Vault.balances MUST still fail with E0214.
    let bad_src = r#"
contract ScalarShadowBad
  entity Vault
    balances: Map<Address, u64>
  action go(v: mut Vault)
    by anyone
    does
      let _y = v.balances[123]
"#;
    let bad_prog = parse_source(bad_src).expect("parse ok");
    let errs = check_program(&bad_prog).expect_err("wrong map key type before shadow must fail");
    assert!(
        errs.iter().any(|d| d.code == "E0214"),
        "expected E0214 for wrong map key type, got: {errs:?}"
    );
}

#[test]
fn branch_shadow_preserves_outer_mut_and_for_var_is_immutable() {
    let branch_src = r#"
contract BranchShadow
  action go(cond: bool)
    by anyone
    does
      let mut x = 1
      if cond
        let x = 2
      x = 3
"#;
    let prog = parse_source(branch_src).expect("parse ok");
    check_program(&prog).expect("immutable shadow inside if branch must not poison outer let mut");

    let for_shadow_src = r#"
contract ForShadowMut
  action go()
    by anyone
    does
      let mut i = 0
      for i in 4
        i = 2
"#;
    let prog = parse_source(for_shadow_src).expect("parse ok");
    let errs = check_program(&prog).expect_err("for loop var shadowing let mut must be immutable");
    assert!(
        errs.iter().any(|d| d.code == "E0205" && d.message.contains("immutable local 'i'")),
        "expected E0205 for reassigning for loop variable 'i', got: {errs:?}"
    );
}

#[test]
fn p2_enum_variant_bitwise_array_and_match_lower_cleanly_to_mir() {
    use zork_ir::mir::{MirBinOp, MirStmt, MirTerminator, MirValue};

    let src = r#"
contract P2Features
  enum Status
    Open
    Closed
  entity State
    arr: Array<u64, 3>
    status: Status = Status::Open
  action go(s: mut State, x: u64, y: u64) -> u64
    by anyone
    does
      s.arr = [10, 20, 30]
      let masked = ~((x & y) | (x ^ y))
      let shifted = (masked << 1) >> 2
      let mut out = shifted
      match s.status
        Status::Open ->
          out = 1
        Status.Closed ->
          out = 2
        _ ->
          out = 0
      return out
"#;
    let prog = parse_source(src).expect("parse ok");
    check_program(&prog).expect("checker must accept P2 features");
    let mir = lower_contract_to_mir(&prog.contracts[0]);
    let func = mir.functions.iter().find(|f| f.name == "go").expect("go fn");

    // Array literal lowered to 3 indexed assignments
    let index_assigns = func
        .blocks
        .iter()
        .flat_map(|b| &b.stmts)
        .filter(|st| matches!(st, MirStmt::Assign { target: MirValue::Index { .. }, .. }))
        .count();
    assert_eq!(index_assigns, 3, "expected 3 indexed assigns for [10, 20, 30]");

    // Match lowered to Branch terminators with Eq comparisons
    let branch_eq_count = func
        .blocks
        .iter()
        .filter(|b| {
            matches!(
                &b.terminator,
                MirTerminator::Branch {
                    cond: MirValue::Binary { op: MirBinOp::Eq, .. },
                    ..
                }
            )
        })
        .count();
    assert_eq!(branch_eq_count, 2, "expected 2 match branch comparisons");
}

#[test]
fn match_rejects_unknown_enum_variant_type() {
    let src = r#"
contract BadMatch
  action go(x: u64)
    by anyone
    does
      match x
        NoSuchEnum::A ->
          return
"#;
    let prog = parse_source(src).expect("parse ok");
    let errs = check_program(&prog).expect_err("unknown enum in match must fail");
    assert!(
        errs.iter().any(|d| d.code == "E0215"),
        "expected E0215 for unknown enum in match pattern, got: {errs:?}"
    );
}

#[test]
fn match_rejects_unknown_variant_of_valid_enum() {
    let src = r#"
contract BadVariantMatch
  enum Status
    Open
    Closed
  action go(s: Status)
    by anyone
    does
      match s
        Status::Bogus ->
          return
"#;
    let prog = parse_source(src).expect("parse ok");
    let errs = check_program(&prog).expect_err("unknown variant of valid enum must fail");
    assert!(
        errs.iter().any(|d| d.code == "E0215" && d.message.contains("Bogus")),
        "expected E0215 mentioning 'Bogus', got: {errs:?}"
    );
}

#[test]
fn match_lowers_to_conditional_if_in_zir() {
    let src = r#"
contract MatchZir
  enum Status
    Open
    Closed
  action go(s: Status) -> u64
    by anyone
    does
      let mut out = 0
      match s
        Status::Open ->
          out = 1
        Status::Closed ->
          out = 2
        _ ->
          out = 3
      return out
"#;
    let prog = parse_source(src).expect("parse ok");
    let mirs = check_program(&prog).expect("checker must accept valid match");
    let go = mirs[0]
        .functions
        .iter()
        .find(|f| f.name == "go")
        .expect("go action");
    // Must branch across arms via MirTerminator::Branch, NOT unconditionally flatten assigns.
    let branches = go
        .blocks
        .iter()
        .filter(|b| matches!(b.terminator, zork_ir::mir::MirTerminator::Branch { .. }))
        .count();
    assert!(
        branches >= 2,
        "expected >= 2 MirTerminator::Branch blocks for match arms, got {branches}"
    );
}
