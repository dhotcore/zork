//! Direct Solana SBF LLVM IR emitter (MIR -> LLVM IR).

use std::collections::{BTreeMap, BTreeSet};
use zork_ir::mir::{MirBinOp, MirBlock, MirFunction, MirModule, MirStmt, MirTerminator, MirType, MirValue};

use crate::type_info::{
    all_literal_pda_seeds, build_record_param_map, canonical_field_key, collect_local_vars,
    collect_str_lits_from_func, const_hash_key_128, first_literal_pda_seeds, func_has_bytes_ops,
    func_has_dynamic_params, func_has_external_call, infer_val_type_with, is_bytes_type, literal_int_seed_bytes,
    param_wire_size, parse_u128_lit,
    signed_bounds, unsigned_max, validate_solana_mir, FunctionTypeInfo,
    ModuleTypeInfo, BYTES_CHUNK_TAG, CALLER_KEY_SEED, INIT_KEY, MAX_BYTES_LEN, OWNER_KEY,
    PUBKEY_HI_TAG,
};

#[derive(Debug, Clone)]
pub(crate) enum ResolvedPdaSeed {
    Literal(Vec<u8>),
    /// Dynamic parameter seed: (param_name, anchor_byte_len).
    Param(String, usize),
    Caller,
}

/// Returns the Anchor-style little-endian byte length for a typed PDA seed parameter.
fn pda_seed_byte_len(ty: &MirType) -> usize {
    match ty {
        MirType::Bool => 1,
        MirType::Uint(bits) | MirType::Int(bits) | MirType::Amount { bits, .. } => {
            ((*bits as usize) / 8).clamp(1, 16)
        }
        MirType::Address => 32,
        _ => 16,
    }
}

/// Resolves all runtime PDA seed checks for a single function.
/// Maps each PDA-typed record parameter at record ordinal `k` to `acct_infos[k]`.
/// Dynamic seeds (`Local(param)`, `Caller`) are resolved against the function's params.
/// Falls back to the first all-literal PDA entity at `acct_infos[0]` if the function
/// takes no record parameters declared in `mir.record_seeds`.
pub(crate) fn resolve_func_pda_checks(
    mir: &MirModule,
    func: &MirFunction,
) -> Vec<(usize, String, Vec<ResolvedPdaSeed>)> {
    if mir.record_seeds.is_empty() {
        return Vec::new();
    }
    let param_types: BTreeMap<&str, &MirType> = func
        .params
        .iter()
        .map(|(n, ty, _)| (n.as_str(), ty))
        .collect();
    let mut checks = Vec::new();
    let mut saw_pda_param = false;
    let mut rec_idx = 0usize;
    for (_, pty, _) in &func.params {
        if let MirType::Record(rec_name) = pty {
            let acct_idx = rec_idx;
            rec_idx += 1;
            if let Some(seeds) = mir.record_seeds.get(rec_name) {
                saw_pda_param = true;
                if seeds.is_empty() {
                    continue;
                }
                let mut resolved = Vec::with_capacity(seeds.len());
                let mut ok = true;
                for s in seeds {
                    match s {
                        MirValue::Str(lit) => {
                            resolved.push(ResolvedPdaSeed::Literal(lit.as_bytes().to_vec()));
                        }
                        MirValue::Int(num) => {
                            resolved.push(ResolvedPdaSeed::Literal(literal_int_seed_bytes(num)));
                        }
                        MirValue::Caller => {
                            resolved.push(ResolvedPdaSeed::Caller);
                        }
                        MirValue::Local(n) => {
                            if let Some(pty) = param_types.get(n.as_str()) {
                                resolved.push(ResolvedPdaSeed::Param(n.clone(), pda_seed_byte_len(pty)));
                            } else {
                                ok = false;
                                break;
                            }
                        }
                        _ => {
                            ok = false;
                            break;
                        }
                    }
                }
                if ok {
                    checks.push((acct_idx, rec_name.clone(), resolved));
                }
            }
        }
    }
    if !saw_pda_param {
        if let Some((rec_name, bytes)) = first_literal_pda_seeds(mir) {
            let seeds = bytes.into_iter().map(ResolvedPdaSeed::Literal).collect();
            checks.push((0, rec_name, seeds));
        }
    }
    checks
}

struct PdaPreAlloc {
    s_arr: String,
    derived: String,
    bump: String,
    seed_bufs: Vec<Option<String>>,
}

fn emit_llvm_pda_allocas(
    out: &mut String,
    ctx: &mut LlvmLowerCtx,
    pda_checks: &[(usize, String, Vec<ResolvedPdaSeed>)],
    all_lit_globals: &BTreeMap<String, Vec<(String, usize)>>,
) -> Vec<Option<PdaPreAlloc>> {
    let mut pre: Vec<Option<PdaPreAlloc>> = Vec::with_capacity(pda_checks.len());
    for (_acct_idx, rec_name, seeds) in pda_checks.iter() {
        let all_lit = seeds.iter().all(|s| matches!(s, ResolvedPdaSeed::Literal(_)));
        if all_lit && all_lit_globals.keys().next().is_some_and(|k| k == rec_name) {
            pre.push(None);
            continue;
        }
        let s_arr = ctx.fresh("pda_seeds");
        let derived = ctx.fresh("pda_drv");
        let bump = ctx.fresh("pda_bmp");
        out.push_str(&format!(
            "  {s_arr} = alloca [{} x i8], align 8\n",
            seeds.len() * 16
        ));
        out.push_str(&format!("  {derived} = alloca [32 x i8], align 1\n"));
        out.push_str(&format!("  {bump} = alloca i8, align 1\n"));
        let lit_syms = all_lit_globals.get(rec_name);
        let mut seed_bufs = Vec::with_capacity(seeds.len());
        for seed in seeds {
            match seed {
                ResolvedPdaSeed::Literal(bytes) if lit_syms.is_none() => {
                    let buf = ctx.fresh("pda_lbuf");
                    out.push_str(&format!(
                        "  {buf} = alloca [{} x i8], align 1\n",
                        bytes.len().max(1)
                    ));
                    seed_bufs.push(Some(buf));
                }
                ResolvedPdaSeed::Caller => {
                    seed_bufs.push(None);
                }
                _ => seed_bufs.push(None),
            }
        }
        pre.push(Some(PdaPreAlloc {
            s_arr,
            derived,
            bump,
            seed_bufs,
        }));
    }
    pre
}

fn emit_llvm_pda_checks(
    out: &mut String,
    ctx: &mut LlvmLowerCtx,
    pda_checks: &[(usize, String, Vec<ResolvedPdaSeed>)],
    pre: &[Option<PdaPreAlloc>],
    all_lit_globals: &BTreeMap<String, Vec<(String, usize)>>,
    sbf_v3_syscalls: bool,
) {
    if pda_checks.is_empty() {
        return;
    }

    for (ci, (acct_idx, rec_name, seeds)) in pda_checks.iter().enumerate() {
        let uid = ctx.tmp_counter;
        ctx.tmp_counter += 1;
        let has_acct = ctx.fresh("pda_has");
        let lbl_chk = format!("pda_chk_{uid}_{ci}");
        let lbl_no = format!("pda_no_acct_{uid}_{ci}");
        let lbl_cmp = format!("pda_cmp_{uid}_{ci}");
        let lbl_ok = format!("pda_ok_{uid}_{ci}");
        let lbl_bad = format!("pda_bad_{uid}_{ci}");
        let acct_off = acct_idx * 56;
        out.push_str(&format!("  ; PDA check for '{rec_name}' at account[{acct_idx}]\n"));
        out.push_str(&format!("  {has_acct} = icmp sgt i64 %num_accounts, {acct_idx}\n"));
        out.push_str(&format!("  br i1 {has_acct}, label %{lbl_chk}, label %{lbl_no}\n"));
        out.push_str(&format!("{lbl_no}:\n  ret i64 1\n"));
        out.push_str(&format!("{lbl_chk}:\n"));
        let akey = ctx.fresh("pda_akey");
        if acct_off == 0 {
            out.push_str(&format!("  {akey} = load ptr, ptr %acct_infos, align 8\n"));
        } else {
            let ap = ctx.fresh("pda_ap");
            out.push_str(&format!("  {ap} = getelementptr i8, ptr %acct_infos, i64 {acct_off}\n"));
            out.push_str(&format!("  {akey} = load ptr, ptr {ap}, align 8\n"));
        }

        // Fast path: all-literal entity with pre-emitted @zork_verify_pda (first entity only)
        let Some(ref pa) = pre[ci] else {
            let rc = ctx.fresh("pda_rc");
            out.push_str(&format!(
                "  {rc} = call i64 @zork_verify_pda(ptr {akey}, ptr %program_id)\n"
            ));
            ctx.check_rc(out, &rc);
            continue;
        };

        // General path: dynamic or secondary PDA entity
        let n_seeds = seeds.len();
        let s_arr = &pa.s_arr;
        let lit_syms = all_lit_globals.get(rec_name);
        for (si, seed) in seeds.iter().enumerate() {
            let off_a = si * 16;
            let off_l = si * 16 + 8;
            let sa = ctx.fresh("pda_sa");
            let sl = ctx.fresh("pda_sl");
            out.push_str(&format!("  {sa} = getelementptr i8, ptr {s_arr}, i64 {off_a}\n"));
            out.push_str(&format!("  {sl} = getelementptr i8, ptr {s_arr}, i64 {off_l}\n"));
            match seed {
                ResolvedPdaSeed::Literal(bytes) => {
                    if let Some(syms) = lit_syms {
                        let (ref sym, len) = syms[si];
                        out.push_str(&format!("  store ptr {sym}, ptr {sa}, align 8\n"));
                        out.push_str(&format!("  store i64 {len}, ptr {sl}, align 8\n"));
                    } else {
                        let buf = pa.seed_bufs[si].as_ref().unwrap();
                        for (bi, b) in bytes.iter().enumerate() {
                            let bp = ctx.fresh("pda_bp");
                            out.push_str(&format!("  {bp} = getelementptr i8, ptr {buf}, i64 {bi}\n"));
                            out.push_str(&format!("  store i8 {b}, ptr {bp}, align 1\n"));
                        }
                        out.push_str(&format!("  store ptr {buf}, ptr {sa}, align 8\n"));
                        out.push_str(&format!("  store i64 {}, ptr {sl}, align 8\n", bytes.len()));
                    }
                }
                ResolvedPdaSeed::Param(pn, byte_len) => {
                    let slot = if *byte_len == 32 {
                        ctx.local_pk_slots.get(pn).or_else(|| ctx.local_slots.get(pn)).expect("param slot missing")
                    } else {
                        ctx.local_slots.get(pn).expect("param slot missing")
                    };
                    out.push_str(&format!("  store ptr {slot}, ptr {sa}, align 8\n"));
                    out.push_str(&format!("  store i64 {byte_len}, ptr {sl}, align 8\n"));
                }
                ResolvedPdaSeed::Caller => {
                    out.push_str(&format!("  store ptr %caller_pk, ptr {sa}, align 8\n"));
                    out.push_str(&format!("  store i64 32, ptr {sl}, align 8\n"));
                }
            }
        }
        let derived = &pa.derived;
        let bump = &pa.bump;
        let rc = ctx.fresh("pda_rc");
        let rc_ok = ctx.fresh("pda_rc_ok");
        let eq = ctx.fresh("pda_eq");
        if sbf_v3_syscalls {
            out.push_str(&format!(
                "  {rc} = call i64 inttoptr (i64 {SYSCALL_SOL_TRY_FIND_PROGRAM_ADDRESS} to ptr)(ptr {s_arr}, i64 {n_seeds}, ptr %program_id, ptr {derived}, ptr {bump})\n"
            ));
        } else {
            out.push_str(&format!(
                "  {rc} = call i64 @sol_try_find_program_address(ptr {s_arr}, i64 {n_seeds}, ptr %program_id, ptr {derived}, ptr {bump})\n"
            ));
        }
        out.push_str(&format!("  {rc_ok} = icmp eq i64 {rc}, 0\n"));
        out.push_str(&format!("  br i1 {rc_ok}, label %{lbl_cmp}, label %{lbl_bad}\n"));
        out.push_str(&format!("{lbl_cmp}:\n"));
        out.push_str(&format!("  {eq} = call i1 @zork_pubkey_eq(ptr {akey}, ptr {derived})\n"));
        out.push_str(&format!("  br i1 {eq}, label %{lbl_ok}, label %{lbl_bad}\n"));
        out.push_str(&format!("{lbl_bad}:\n  ret i64 19\n"));
        out.push_str(&format!("{lbl_ok}:\n"));
    }
}


const SYSCALL_SOL_LOG: u64 = 0x2075_59bd;
const SYSCALL_SOL_SET_RETURN_DATA: u64 = 0xa226_d3eb;
const SYSCALL_SOL_GET_CLOCK_SYSVAR: u64 = 0xd56b_5fe9;
const SYSCALL_ABORT: u64 = 0xb6fc_1a11;
const SYSCALL_SOL_INVOKE_SIGNED_C: u64 = 0xa22b_9c85;
#[allow(dead_code)]
const SYSCALL_SOL_CREATE_PROGRAM_ADDRESS: u64 = 0x9377_323c;
const SYSCALL_SOL_TRY_FIND_PROGRAM_ADDRESS: u64 = 0x4850_4a38;
#[allow(dead_code)]
const SYSCALL_SOL_SHA256: u64 = 0x11f4_9d86;

struct LlvmLowerCtx {
    tmp_counter: usize,
    record_types: BTreeMap<String, String>,
    var_types: BTreeMap<String, MirType>,
    field_types: BTreeMap<(String, String), MirType>,
    singleton_records: BTreeSet<String>,
    seeded_records: BTreeSet<String>,
    local_slots: BTreeMap<String, String>,
    local_pk_slots: BTreeMap<String, String>,
    local_bytes_slots: BTreeMap<String, (String, String)>,
    event_globals: BTreeMap<String, (String, usize)>,
    error_globals: BTreeMap<String, (String, usize)>,
    error_codes: BTreeMap<String, u64>,
    str_globals: BTreeMap<String, (String, usize)>,
    pda_seed_globals: Vec<(String, usize)>,
    ret_slot: Option<String>,
    ret_pk_slot: Option<String>,
    ret_bytes_slot: Option<String>,
    bytes_tmp_a: Option<String>,
    bytes_tmp_b: Option<String>,
    pk_tmp_a: Option<String>,
    pk_tmp_b: Option<String>,
    pk_auth_slot: Option<String>,
    cpi_ix_slot: Option<String>,
    ret_ty: MirType,
    is_init: bool,
    sbf_v3_syscalls: bool,
}

impl LlvmLowerCtx {
    fn new(func: &MirFunction, mod_info: &ModuleTypeInfo, is_init: bool, sbf_v3_syscalls: bool) -> Self {
        let record_types = build_record_param_map(func);
        let var_types = FunctionTypeInfo::from_func(func, &record_types, &mod_info.field_types).var_types;
        Self {
            tmp_counter: 0,
            record_types,
            var_types,
            field_types: mod_info.field_types.clone(),
            singleton_records: mod_info.singleton_records.clone(),
            seeded_records: mod_info.seeded_records.clone(),
            local_slots: BTreeMap::new(),
            local_pk_slots: BTreeMap::new(),
            local_bytes_slots: BTreeMap::new(),
            event_globals: BTreeMap::new(),
            error_globals: BTreeMap::new(),
            error_codes: mod_info.error_codes.clone(),
            str_globals: BTreeMap::new(),
            pda_seed_globals: Vec::new(),
            ret_slot: None,
            ret_pk_slot: None,
            ret_bytes_slot: None,
            bytes_tmp_a: None,
            bytes_tmp_b: None,
            pk_tmp_a: None,
            pk_tmp_b: None,
            pk_auth_slot: None,
            cpi_ix_slot: None,
            ret_ty: func.ret_ty.clone(),
            is_init,
            sbf_v3_syscalls,
        }
    }

    fn is_signed_val(&self, val: &MirValue) -> bool {
        let ti = FunctionTypeInfo {
            record_types: &self.record_types,
            var_types: self.var_types.clone(),
            field_types: &self.field_types,
        };
        ti.is_signed_val(val)
    }

    fn is_address_val(&self, val: &MirValue) -> bool {
        matches!(
            infer_val_type_with(val, &self.record_types, &self.var_types, &self.field_types, false),
            Some(MirType::Address)
        )
    }

    fn is_bytes_val(&self, val: &MirValue) -> bool {
        matches!(
            infer_val_type_with(val, &self.record_types, &self.var_types, &self.field_types, false),
            Some(MirType::String | MirType::Bytes)
        )
    }

    fn lower_bytes_val(&mut self, out: &mut String, val: &MirValue, scratch: &str) -> Option<(String, String)> {
        match val {
            MirValue::Str(s) => {
                let (sym, len) = self.str_globals.get(s)?.clone();
                Some((sym, format!("{len}")))
            }
            MirValue::Local(name) => {
                if let Some((buf_slot, len_slot)) = self.local_bytes_slots.get(name).cloned() {
                    let lv = self.fresh("blen");
                    out.push_str(&format!("  {lv} = load i64, ptr {len_slot}, align 1\n"));
                    Some((buf_slot, lv))
                } else if self.is_bytes_val(val) {
                    let key = self.lower_key(out, val);
                    let lv = self.fresh("blen");
                    out.push_str(&format!(
                        "  {lv} = call i64 @zork_kv_get_bytes(ptr %data, i64 %data_len, i128 {key}, ptr {scratch}, i64 {MAX_BYTES_LEN})\n"
                    ));
                    Some((scratch.to_string(), lv))
                } else {
                    None
                }
            }
            MirValue::Field { .. } | MirValue::Index { .. } if self.is_bytes_val(val) => {
                let key = self.lower_key(out, val);
                let lv = self.fresh("blen");
                out.push_str(&format!(
                    "  {lv} = call i64 @zork_kv_get_bytes(ptr %data, i64 %data_len, i128 {key}, ptr {scratch}, i64 {MAX_BYTES_LEN})\n"
                ));
                Some((scratch.to_string(), lv))
            }
            _ => None,
        }
    }

    fn resource_op_bits(&self, target: &MirValue, amount: &MirValue) -> Option<u16> {
        let ti = FunctionTypeInfo {
            record_types: &self.record_types,
            var_types: self.var_types.clone(),
            field_types: &self.field_types,
        };
        ti.resource_op_bits(target, amount)
    }

    fn fresh(&mut self, prefix: &str) -> String {
        let id = self.tmp_counter;
        self.tmp_counter += 1;
        format!("%{prefix}_{id}")
    }

    fn check_rc(&mut self, out: &mut String, rc: &str) {
        let ok = self.fresh("kv_ok");
        let ok_lbl = format!("kv_pass_{}", self.tmp_counter);
        let fail_lbl = format!("kv_err_{}", self.tmp_counter);
        self.tmp_counter += 1;
        out.push_str(&format!("  {ok} = icmp eq i64 {rc}, 0\n"));
        out.push_str(&format!("  br i1 {ok}, label %{ok_lbl}, label %{fail_lbl}\n"));
        out.push_str(&format!("{fail_lbl}:\n  ret i64 {rc}\n"));
        out.push_str(&format!("{ok_lbl}:\n"));
    }

    fn lower_key(&mut self, out: &mut String, val: &MirValue) -> String {
        match val {
            MirValue::Field { base, field } => {
                let fkey = canonical_field_key(base, field, &self.record_types);
                let id_reg = if self.record_types.contains_key(base) {
                    self.lower_val(out, &MirValue::Local(base.clone()))
                } else {
                    "0".into()
                };
                let dst = self.fresh("fkey");
                out.push_str(&format!(
                    "  {dst} = call i128 @zork_hash_combine(i128 {fkey}, i128 {id_reg})\n"
                ));
                dst
            }
            MirValue::Index { base, index } => {
                let bkey = self.lower_key(out, base);
                let idx_reg = self.lower_val(out, index);
                let dst = self.fresh("ikey");
                out.push_str(&format!(
                    "  {dst} = call i128 @zork_hash_combine(i128 {bkey}, i128 {idx_reg})\n"
                ));
                dst
            }
            MirValue::Local(n) => {
                let lkey = const_hash_key_128(&format!("local.{n}"));
                if self.local_slots.contains_key(n) {
                    let v = self.lower_val(out, &MirValue::Local(n.clone()));
                    let dst = self.fresh("lkey");
                    out.push_str(&format!(
                        "  {dst} = call i128 @zork_hash_combine(i128 {lkey}, i128 {v})\n"
                    ));
                    dst
                } else {
                    format!("{lkey}")
                }
            }
            MirValue::Owner => format!("{OWNER_KEY}"),
            MirValue::Caller => {
                let dst = self.fresh("ckey");
                out.push_str(&format!(
                    "  {dst} = call i128 @zork_hash_combine(i128 {CALLER_KEY_SEED}, i128 %caller)\n"
                ));
                dst
            }
            other => {
                let v = self.lower_val(out, other);
                let dst = self.fresh("vkey");
                out.push_str(&format!(
                    "  {dst} = call i128 @zork_hash_combine(i128 {}, i128 {v})\n",
                    const_hash_key_128("ZORKKEY")
                ));
                dst
            }
        }
    }

    fn lower_res_key(&mut self, out: &mut String, val: &MirValue) -> String {
        if let MirValue::Local(name) = val {
            if self.record_types.contains_key(name) && self.local_slots.contains_key(name) {
                let fkey = canonical_field_key(name, "amount", &self.record_types);
                let id_reg = self.lower_val(out, &MirValue::Local(name.clone()));
                let dst = self.fresh("rkey");
                out.push_str(&format!(
                    "  {dst} = call i128 @zork_hash_combine(i128 {fkey}, i128 {id_reg})\n"
                ));
                return dst;
            }
        }
        self.lower_key(out, val)
    }

    fn lower_pubkey_ptr(&mut self, out: &mut String, val: &MirValue, scratch: &str) -> Option<String> {
        match val {
            MirValue::Caller => Some("%caller_pk".into()),
            MirValue::Owner => {
                out.push_str(&format!(
                    "  call void @zork_kv_get_pubkey(ptr %data, i64 %data_len, i128 {OWNER_KEY}, ptr {scratch})\n"
                ));
                Some(scratch.to_string())
            }
            MirValue::Local(name) => {
                self.local_pk_slots.get(name).cloned()
            }
            MirValue::Field { .. } | MirValue::Index { .. } if self.is_address_val(val) => {
                let key = self.lower_key(out, val);
                out.push_str(&format!(
                    "  call void @zork_kv_get_pubkey(ptr %data, i64 %data_len, i128 {key}, ptr {scratch})\n"
                ));
                Some(scratch.to_string())
            }
            _ => None,
        }
    }

    fn lower_val(&mut self, out: &mut String, val: &MirValue) -> String {
        match val {
            MirValue::Bool(true) => "1".into(),
            MirValue::Bool(false) => "0".into(),
            MirValue::Int(s) => format!("{}", parse_u128_lit(s)),
            MirValue::Str(s) => format!("{}", const_hash_key_128(s)),
            MirValue::Caller => "%caller".into(),
            MirValue::Owner => {
                let dst = self.fresh("owner");
                out.push_str(&format!(
                    "  {dst} = call i128 @zork_kv_get_pubkey_hash(ptr %data, i64 %data_len, i128 {OWNER_KEY})\n"
                ));
                dst
            }
            MirValue::Local(name) => {
                if let Some(slot) = self.local_slots.get(name).cloned() {
                    let dst = self.fresh("loc");
                    out.push_str(&format!("  {dst} = load i128, ptr {slot}, align 1\n"));
                    dst
                } else if name == "timestamp" {
                    let dst = self.fresh("ts");
                    out.push_str(&format!("  {dst} = call i128 @zork_get_clock_timestamp()\n"));
                    dst
                } else {
                    let key = const_hash_key_128(&format!("local.{name}"));
                    let dst = self.fresh("loc");
                    out.push_str(&format!("  {dst} = call i128 @zork_kv_get(ptr %data, i64 %data_len, i128 {key})\n"));
                    dst
                }
            }
            MirValue::Field { .. } | MirValue::Index { .. } => {
                let key = self.lower_key(out, val);
                let dst = self.fresh("fld");
                if self.is_address_val(val) {
                    out.push_str(&format!(
                        "  {dst} = call i128 @zork_kv_get_pubkey_hash(ptr %data, i64 %data_len, i128 {key})\n"
                    ));
                } else {
                    out.push_str(&format!("  {dst} = call i128 @zork_kv_get(ptr %data, i64 %data_len, i128 {key})\n"));
                }
                dst
            }
            MirValue::MapLiteral(_) | MirValue::ArrayLiteral(_) => "0".into(),
            MirValue::Not(inner) => {
                let v = self.lower_val(out, inner);
                let cmp = self.fresh("not_cmp");
                let dst = self.fresh("not");
                out.push_str(&format!("  {cmp} = icmp eq i128 {v}, 0\n"));
                out.push_str(&format!("  {dst} = zext i1 {cmp} to i128\n"));
                dst
            }
            MirValue::BitNot { inner, ty } => {
                let v = self.lower_val(out, inner);
                let raw = self.fresh("bnot");
                out.push_str(&format!("  {raw} = xor i128 {v}, -1\n"));
                if let Some(MirType::Uint(bits) | MirType::Amount { bits, .. }) = ty {
                    if *bits > 0 && *bits < 128 {
                        let mask: u128 = (1u128 << *bits) - 1;
                        let masked = self.fresh("bnot_m");
                        out.push_str(&format!("  {masked} = and i128 {raw}, {mask}\n"));
                        masked
                    } else {
                        raw
                    }
                } else {
                    raw
                }
            }
            MirValue::Binary { op, lhs, rhs } => {
                if matches!(op, MirBinOp::Eq | MirBinOp::NotEq) {
                    if (self.is_bytes_val(lhs) || self.is_bytes_val(rhs))
                        && self.bytes_tmp_a.is_some()
                        && self.bytes_tmp_b.is_some()
                    {
                        let ba = self.bytes_tmp_a.clone().unwrap();
                        let bb = self.bytes_tmp_b.clone().unwrap();
                        if let (Some((lp, ll)), Some((rp, rl))) = (
                            self.lower_bytes_val(out, lhs, &ba),
                            self.lower_bytes_val(out, rhs, &bb),
                        ) {
                            let eq = self.fresh("by_eq");
                            out.push_str(&format!(
                                "  {eq} = call i1 @zork_bytes_eq(ptr {lp}, i64 {ll}, ptr {rp}, i64 {rl})\n"
                            ));
                            let res1 = if matches!(op, MirBinOp::Eq) {
                                eq
                            } else {
                                let ne = self.fresh("by_ne");
                                out.push_str(&format!("  {ne} = xor i1 {eq}, 1\n"));
                                ne
                            };
                            let dst = self.fresh("bin");
                            out.push_str(&format!("  {dst} = zext i1 {res1} to i128\n"));
                            return dst;
                        }
                    }
                    if let (Some(ta), Some(tb)) = (self.pk_tmp_a.clone(), self.pk_tmp_b.clone()) {
                        let is_zero_rhs = matches!(rhs.as_ref(), MirValue::Int(s) if parse_u128_lit(s) == 0);
                        let is_zero_lhs = matches!(lhs.as_ref(), MirValue::Int(s) if parse_u128_lit(s) == 0);
                        if self.is_address_val(lhs) && self.is_address_val(rhs) {
                            if let (Some(lptr), Some(rptr)) = (
                                self.lower_pubkey_ptr(out, lhs, &ta),
                                self.lower_pubkey_ptr(out, rhs, &tb),
                            ) {
                                let eq = self.fresh("pk_eq");
                                out.push_str(&format!(
                                    "  {eq} = call i1 @zork_pubkey_eq(ptr {lptr}, ptr {rptr})\n"
                                ));
                                let res1 = if matches!(op, MirBinOp::Eq) {
                                    eq
                                } else {
                                    let ne = self.fresh("pk_ne");
                                    out.push_str(&format!("  {ne} = xor i1 {eq}, 1\n"));
                                    ne
                                };
                                let dst = self.fresh("bin");
                                out.push_str(&format!("  {dst} = zext i1 {res1} to i128\n"));
                                return dst;
                            }
                        } else if is_zero_rhs && self.is_address_val(lhs) {
                            if let Some(lptr) = self.lower_pubkey_ptr(out, lhs, &ta) {
                                let z = self.fresh("pk_z");
                                out.push_str(&format!("  {z} = call i1 @zork_pubkey_is_zero(ptr {lptr})\n"));
                                let res1 = if matches!(op, MirBinOp::Eq) {
                                    z
                                } else {
                                    let nz = self.fresh("pk_nz");
                                    out.push_str(&format!("  {nz} = xor i1 {z}, 1\n"));
                                    nz
                                };
                                let dst = self.fresh("bin");
                                out.push_str(&format!("  {dst} = zext i1 {res1} to i128\n"));
                                return dst;
                            }
                        } else if is_zero_lhs && self.is_address_val(rhs) {
                            if let Some(rptr) = self.lower_pubkey_ptr(out, rhs, &tb) {
                                let z = self.fresh("pk_z");
                                out.push_str(&format!("  {z} = call i1 @zork_pubkey_is_zero(ptr {rptr})\n"));
                                let res1 = if matches!(op, MirBinOp::Eq) {
                                    z
                                } else {
                                    let nz = self.fresh("pk_nz");
                                    out.push_str(&format!("  {nz} = xor i1 {z}, 1\n"));
                                    nz
                                };
                                let dst = self.fresh("bin");
                                out.push_str(&format!("  {dst} = zext i1 {res1} to i128\n"));
                                return dst;
                            }
                        }
                    }
                }
                let l = self.lower_val(out, lhs);
                let r = self.lower_val(out, rhs);
                let signed = self.is_signed_val(lhs) || self.is_signed_val(rhs);
                let dst = self.fresh("bin");
                match op {
                    MirBinOp::Add => out.push_str(&format!("  {dst} = add i128 {l}, {r}\n")),
                    MirBinOp::Sub => out.push_str(&format!("  {dst} = sub i128 {l}, {r}\n")),
                    MirBinOp::Mul => {
                        let pair = self.fresh("mul_pair");
                        let helper = if signed { "zork_smul_ov_i128" } else { "zork_umul_ov_i128" };
                        out.push_str(&format!("  {pair} = call {{ i128, i1 }} @{helper}(i128 {l}, i128 {r})\n"));
                        out.push_str(&format!("  {dst} = extractvalue {{ i128, i1 }} {pair}, 0\n"));
                    }
                    MirBinOp::Div | MirBinOp::Rem => {
                        let nz = self.fresh("nz");
                        let ok_lbl = format!("bdiv_ok_{}", self.tmp_counter);
                        let fail_lbl = format!("bdiv_zero_{}", self.tmp_counter);
                        self.tmp_counter += 1;
                        out.push_str(&format!("  {nz} = icmp ne i128 {r}, 0\n"));
                        out.push_str(&format!("  br i1 {nz}, label %{ok_lbl}, label %{fail_lbl}\n"));
                        out.push_str(&format!("{fail_lbl}:\n  ret i64 6\n"));
                        out.push_str(&format!("{ok_lbl}:\n"));
                        if signed {
                            let is_min = self.fresh("is_smin");
                            let is_neg1 = self.fresh("is_neg1");
                            let is_ov = self.fresh("sdiv_ov");
                            let ok2_lbl = format!("bdiv_ok2_{}", self.tmp_counter);
                            let ov_lbl = format!("bdiv_ov_{}", self.tmp_counter);
                            self.tmp_counter += 1;
                            out.push_str(&format!("  {is_min} = icmp eq i128 {l}, {}\n", i128::MIN));
                            out.push_str(&format!("  {is_neg1} = icmp eq i128 {r}, -1\n"));
                            out.push_str(&format!("  {is_ov} = and i1 {is_min}, {is_neg1}\n"));
                            out.push_str(&format!("  br i1 {is_ov}, label %{ov_lbl}, label %{ok2_lbl}\n"));
                            out.push_str(&format!("{ov_lbl}:\n  ret i64 11\n"));
                            out.push_str(&format!("{ok2_lbl}:\n"));
                            let helper = if *op == MirBinOp::Div { "zork_sdiv_i128" } else { "zork_srem_i128" };
                            out.push_str(&format!("  {dst} = call i128 @{helper}(i128 {l}, i128 {r})\n"));
                        } else {
                            let helper = if *op == MirBinOp::Div { "zork_udiv_i128" } else { "zork_urem_i128" };
                            out.push_str(&format!("  {dst} = call i128 @{helper}(i128 {l}, i128 {r})\n"));
                        }
                    }
                    MirBinOp::And | MirBinOp::Or => {
                        let lb = self.fresh("lbool");
                        let rb = self.fresh("rbool");
                        let comb = self.fresh("lcomb");
                        let instr = if *op == MirBinOp::And { "and" } else { "or" };
                        out.push_str(&format!("  {lb} = icmp ne i128 {l}, 0\n"));
                        out.push_str(&format!("  {rb} = icmp ne i128 {r}, 0\n"));
                        out.push_str(&format!("  {comb} = {instr} i1 {lb}, {rb}\n"));
                        out.push_str(&format!("  {dst} = zext i1 {comb} to i128\n"));
                    }
                    MirBinOp::BitAnd => out.push_str(&format!("  {dst} = and i128 {l}, {r}\n")),
                    MirBinOp::BitOr => out.push_str(&format!("  {dst} = or i128 {l}, {r}\n")),
                    MirBinOp::BitXor => out.push_str(&format!("  {dst} = xor i128 {l}, {r}\n")),
                    MirBinOp::Shl | MirBinOp::Shr => {
                        let helper = if *op == MirBinOp::Shl {
                            "@zork_shl_i128"
                        } else {
                            "@zork_lshr_i128"
                        };
                        out.push_str(&format!(
                            "  {dst} = call i128 {helper}(i128 {l}, i128 {r})\n"
                        ));
                    }
                    MirBinOp::Eq | MirBinOp::NotEq | MirBinOp::Lt | MirBinOp::LtEq | MirBinOp::Gt | MirBinOp::GtEq => {
                        let pred = match op {
                            MirBinOp::Eq => "eq",
                            MirBinOp::NotEq => "ne",
                            MirBinOp::Lt => if signed { "slt" } else { "ult" },
                            MirBinOp::LtEq => if signed { "sle" } else { "ule" },
                            MirBinOp::Gt => if signed { "sgt" } else { "ugt" },
                            MirBinOp::GtEq => if signed { "sge" } else { "uge" },
                            _ => unreachable!(),
                        };
                        let cmp = self.fresh("cmp");
                        out.push_str(&format!("  {cmp} = icmp {pred} i128 {l}, {r}\n"));
                        out.push_str(&format!("  {dst} = zext i1 {cmp} to i128\n"));
                    }
                }
                dst
            }
        }
    }

    fn emit_unsigned_range_check(&mut self, out: &mut String, val: &str, bits: u16, err_code: u64) {
        if bits > 0 && bits < 128 {
            let max_u = unsigned_max(bits);
            let bad = self.fresh("urange_bad");
            let ok_lbl = format!("urange_ok_{}", self.tmp_counter);
            let fail_lbl = format!("urange_err_{}", self.tmp_counter);
            self.tmp_counter += 1;
            out.push_str(&format!("  {bad} = icmp ugt i128 {val}, {max_u}\n"));
            out.push_str(&format!("  br i1 {bad}, label %{fail_lbl}, label %{ok_lbl}\n"));
            out.push_str(&format!("{fail_lbl}:\n  ret i64 {err_code}\n"));
            out.push_str(&format!("{ok_lbl}:\n"));
        }
    }

    fn emit_signed_range_check(&mut self, out: &mut String, val: &str, bits: u16, err_code: u64) {
        if bits > 0 && bits < 128 {
            let (min_v, max_v) = signed_bounds(bits);
            let lo_bad = self.fresh("srange_lo");
            let hi_bad = self.fresh("srange_hi");
            let bad = self.fresh("srange_bad");
            let ok_lbl = format!("srange_ok_{}", self.tmp_counter);
            let fail_lbl = format!("srange_err_{}", self.tmp_counter);
            self.tmp_counter += 1;
            out.push_str(&format!("  {lo_bad} = icmp slt i128 {val}, {min_v}\n"));
            out.push_str(&format!("  {hi_bad} = icmp sgt i128 {val}, {max_v}\n"));
            out.push_str(&format!("  {bad} = or i1 {lo_bad}, {hi_bad}\n"));
            out.push_str(&format!("  br i1 {bad}, label %{fail_lbl}, label %{ok_lbl}\n"));
            out.push_str(&format!("{fail_lbl}:\n  ret i64 {err_code}\n"));
            out.push_str(&format!("{ok_lbl}:\n"));
        }
    }

    fn emit_error_log(&self, out: &mut String, name: &str) {
        if let Some((sym, len)) = self.error_globals.get(name) {
            if self.sbf_v3_syscalls {
                out.push_str(&format!(
                    "  call void inttoptr (i64 {SYSCALL_SOL_LOG} to ptr)(ptr {sym}, i64 {len}) ; error {name}\n"
                ));
            } else {
                out.push_str(&format!(
                    "  call void @sol_log_(ptr {sym}, i64 {len}) ; error {name}\n"
                ));
            }
        }
    }

    fn lower_stmt(&mut self, out: &mut String, stmt: &MirStmt) {
        match stmt {
            MirStmt::Require { cond, error, .. } => {
                let cv = self.lower_val(out, cond);
                let ok = self.fresh("req_ok");
                let ok_lbl = format!("req_pass_{}", self.tmp_counter);
                let fail_lbl = format!("req_fail_{}", self.tmp_counter);
                self.tmp_counter += 1;
                out.push_str(&format!("  {ok} = icmp ne i128 {cv}, 0\n"));
                out.push_str(&format!("  br i1 {ok}, label %{ok_lbl}, label %{fail_lbl}\n"));
                out.push_str(&format!("{fail_lbl}:\n"));
                if let Some(err_ref) = error {
                    if let Some(&code) = self.error_codes.get(&err_ref.name) {
                        self.emit_error_log(out, &err_ref.name);
                        out.push_str(&format!("  ret i64 {code}\n"));
                    } else {
                        out.push_str("  ret i64 10\n");
                    }
                } else {
                    out.push_str("  ret i64 10\n");
                }
                out.push_str(&format!("{ok_lbl}:\n"));
            }
            MirStmt::Assign { target, value } => {
                if let MirValue::MapLiteral(entries) = value {
                    let base = self.lower_key(out, target);
                    for (k, v) in entries {
                        let kv = self.lower_val(out, k);
                        let vv = self.lower_val(out, v);
                        let key_reg = self.fresh("mkey");
                        let rc = self.fresh("rc");
                        out.push_str(&format!(
                            "  {key_reg} = call i128 @zork_hash_combine(i128 {base}, i128 {kv})\n"
                        ));
                        out.push_str(&format!(
                            "  {rc} = call i64 @zork_kv_set(ptr %data, i64 %data_len, i128 {key_reg}, i128 {vv})\n"
                        ));
                        self.check_rc(out, &rc);
                    }
                } else if let MirValue::Local(name) = target {
                    if let Some(slot) = self.local_slots.get(name).cloned() {
                        if let (Some((bslot, lslot)), Some(ba)) =
                            (self.local_bytes_slots.get(name).cloned(), self.bytes_tmp_a.clone())
                        {
                            if let Some((src_ptr, src_len)) = self.lower_bytes_val(out, value, &ba) {
                                out.push_str(&format!(
                                    "  call void @zork_copy_bytes(ptr {bslot}, ptr {src_ptr}, i64 {src_len})\n"
                                ));
                                out.push_str(&format!("  store i64 {src_len}, ptr {lslot}, align 1\n"));
                                let lz = self.fresh("blen_z");
                                out.push_str(&format!("  {lz} = zext i64 {src_len} to i128\n"));
                                out.push_str(&format!("  store i128 {lz}, ptr {slot}, align 1\n"));
                            } else {
                                let vv = self.lower_val(out, value);
                                out.push_str(&format!("  store i128 {vv}, ptr {slot}, align 1\n"));
                            }
                        } else if let (Some(pk_slot), Some(ta)) = (self.local_pk_slots.get(name).cloned(), self.pk_tmp_a.clone()) {
                            if let Some(src_ptr) = self.lower_pubkey_ptr(out, value, &ta) {
                                out.push_str(&format!("  call void @zork_copy_pubkey32(ptr {pk_slot}, ptr {src_ptr})\n"));
                                let h = self.fresh("pk_h");
                                out.push_str(&format!("  {h} = call i128 @zork_hash_pubkey(ptr {pk_slot})\n"));
                                out.push_str(&format!("  store i128 {h}, ptr {slot}, align 1\n"));
                            } else if matches!(value, MirValue::Int(s) if parse_u128_lit(s) == 0) {
                                out.push_str(&format!("  call void @zork_zero_pubkey32(ptr {pk_slot})\n"));
                                out.push_str(&format!("  store i128 0, ptr {slot}, align 1\n"));
                            } else {
                                let vv = self.lower_val(out, value);
                                out.push_str(&format!("  store i128 {vv}, ptr {slot}, align 1\n"));
                            }
                        } else {
                            let vv = self.lower_val(out, value);
                            out.push_str(&format!("  store i128 {vv}, ptr {slot}, align 1\n"));
                        }
                    } else if self.is_bytes_val(target) {
                        if let Some(ba) = self.bytes_tmp_a.clone() {
                            if let Some((src_ptr, src_len)) = self.lower_bytes_val(out, value, &ba) {
                                let key = self.lower_key(out, target);
                                let rc = self.fresh("rc");
                                out.push_str(&format!(
                                    "  {rc} = call i64 @zork_kv_set_bytes(ptr %data, i64 %data_len, i128 {key}, ptr {src_ptr}, i64 {src_len})\n"
                                ));
                                self.check_rc(out, &rc);
                            } else {
                                let vv = self.lower_val(out, value);
                                let key = self.lower_key(out, target);
                                let rc = self.fresh("rc");
                                out.push_str(&format!(
                                    "  {rc} = call i64 @zork_kv_set(ptr %data, i64 %data_len, i128 {key}, i128 {vv})\n"
                                ));
                                self.check_rc(out, &rc);
                            }
                        } else {
                            let vv = self.lower_val(out, value);
                            let key = self.lower_key(out, target);
                            let rc = self.fresh("rc");
                            out.push_str(&format!(
                                "  {rc} = call i64 @zork_kv_set(ptr %data, i64 %data_len, i128 {key}, i128 {vv})\n"
                            ));
                            self.check_rc(out, &rc);
                        }
                    } else if self.is_address_val(target) {
                        if let Some(ta) = self.pk_tmp_a.clone() {
                            if let Some(src_ptr) = self.lower_pubkey_ptr(out, value, &ta) {
                                let key = self.lower_key(out, target);
                                let rc = self.fresh("rc");
                                out.push_str(&format!(
                                    "  {rc} = call i64 @zork_kv_set_pubkey(ptr %data, i64 %data_len, i128 {key}, ptr {src_ptr})\n"
                                ));
                                self.check_rc(out, &rc);
                            } else if matches!(value, MirValue::Int(s) if parse_u128_lit(s) == 0) {
                                let key = self.lower_key(out, target);
                                out.push_str(&format!("  call void @zork_zero_pubkey32(ptr {ta})\n"));
                                let rc = self.fresh("rc");
                                out.push_str(&format!(
                                    "  {rc} = call i64 @zork_kv_set_pubkey(ptr %data, i64 %data_len, i128 {key}, ptr {ta})\n"
                                ));
                                self.check_rc(out, &rc);
                            } else {
                                let vv = self.lower_val(out, value);
                                let key = self.lower_key(out, target);
                                let rc = self.fresh("rc");
                                out.push_str(&format!(
                                    "  {rc} = call i64 @zork_kv_set(ptr %data, i64 %data_len, i128 {key}, i128 {vv})\n"
                                ));
                                self.check_rc(out, &rc);
                            }
                        } else {
                            let vv = self.lower_val(out, value);
                            let key = self.lower_key(out, target);
                            let rc = self.fresh("rc");
                            out.push_str(&format!(
                                "  {rc} = call i64 @zork_kv_set(ptr %data, i64 %data_len, i128 {key}, i128 {vv})\n"
                            ));
                            self.check_rc(out, &rc);
                        }
                    } else {
                        let vv = self.lower_val(out, value);
                        let key = self.lower_key(out, target);
                        let rc = self.fresh("rc");
                        out.push_str(&format!(
                            "  {rc} = call i64 @zork_kv_set(ptr %data, i64 %data_len, i128 {key}, i128 {vv})\n"
                        ));
                        self.check_rc(out, &rc);
                    }
                } else if self.is_bytes_val(target) {
                    if let Some(ba) = self.bytes_tmp_a.clone() {
                        if let Some((src_ptr, src_len)) = self.lower_bytes_val(out, value, &ba) {
                            let key = self.lower_key(out, target);
                            let rc = self.fresh("rc");
                            out.push_str(&format!(
                                "  {rc} = call i64 @zork_kv_set_bytes(ptr %data, i64 %data_len, i128 {key}, ptr {src_ptr}, i64 {src_len})\n"
                            ));
                            self.check_rc(out, &rc);
                        } else {
                            let vv = self.lower_val(out, value);
                            let key = self.lower_key(out, target);
                            let rc = self.fresh("rc");
                            out.push_str(&format!(
                                "  {rc} = call i64 @zork_kv_set(ptr %data, i64 %data_len, i128 {key}, i128 {vv})\n"
                            ));
                            self.check_rc(out, &rc);
                        }
                    } else {
                        let vv = self.lower_val(out, value);
                        let key = self.lower_key(out, target);
                        let rc = self.fresh("rc");
                        out.push_str(&format!(
                            "  {rc} = call i64 @zork_kv_set(ptr %data, i64 %data_len, i128 {key}, i128 {vv})\n"
                        ));
                        self.check_rc(out, &rc);
                    }
                } else if self.is_address_val(target) {
                    if let Some(ta) = self.pk_tmp_a.clone() {
                        if let Some(src_ptr) = self.lower_pubkey_ptr(out, value, &ta) {
                            let key = self.lower_key(out, target);
                            let rc = self.fresh("rc");
                            out.push_str(&format!(
                                "  {rc} = call i64 @zork_kv_set_pubkey(ptr %data, i64 %data_len, i128 {key}, ptr {src_ptr})\n"
                            ));
                            self.check_rc(out, &rc);
                        } else if matches!(value, MirValue::Int(s) if parse_u128_lit(s) == 0) {
                            let key = self.lower_key(out, target);
                            out.push_str(&format!("  call void @zork_zero_pubkey32(ptr {ta})\n"));
                            let rc = self.fresh("rc");
                            out.push_str(&format!(
                                "  {rc} = call i64 @zork_kv_set_pubkey(ptr %data, i64 %data_len, i128 {key}, ptr {ta})\n"
                            ));
                            self.check_rc(out, &rc);
                        } else {
                            let vv = self.lower_val(out, value);
                            let key = self.lower_key(out, target);
                            let rc = self.fresh("rc");
                            out.push_str(&format!(
                                "  {rc} = call i64 @zork_kv_set(ptr %data, i64 %data_len, i128 {key}, i128 {vv})\n"
                            ));
                            self.check_rc(out, &rc);
                        }
                    } else {
                        let vv = self.lower_val(out, value);
                        let key = self.lower_key(out, target);
                        let rc = self.fresh("rc");
                        out.push_str(&format!(
                            "  {rc} = call i64 @zork_kv_set(ptr %data, i64 %data_len, i128 {key}, i128 {vv})\n"
                        ));
                        self.check_rc(out, &rc);
                    }
                } else {
                    let vv = self.lower_val(out, value);
                    let key = self.lower_key(out, target);
                    let rc = self.fresh("rc");
                    out.push_str(&format!(
                        "  {rc} = call i64 @zork_kv_set(ptr %data, i64 %data_len, i128 {key}, i128 {vv})\n"
                    ));
                    self.check_rc(out, &rc);
                }
            }
            MirStmt::CheckedBinOp { dst, op, lhs, rhs, ty } => {
                let l = self.lower_val(out, lhs);
                let r = self.lower_val(out, rhs);
                let is_signed_arith = matches!(ty, MirType::Int(_));
                let is_signed_cmp = matches!(
                    op,
                    MirBinOp::Lt | MirBinOp::LtEq | MirBinOp::Gt | MirBinOp::GtEq
                ) && (self.is_signed_val(lhs) || self.is_signed_val(rhs));
                let res = self.fresh("chk_res");
                match op {
                    MirBinOp::Add | MirBinOp::Sub | MirBinOp::Mul => {
                        let callee = match (op, is_signed_arith) {
                            (MirBinOp::Add, false) => "llvm.uadd.with.overflow.i128",
                            (MirBinOp::Sub, false) => "llvm.usub.with.overflow.i128",
                            (MirBinOp::Mul, false) => "zork_umul_ov_i128",
                            (MirBinOp::Add, true) => "llvm.sadd.with.overflow.i128",
                            (MirBinOp::Sub, true) => "llvm.ssub.with.overflow.i128",
                            (MirBinOp::Mul, true) => "zork_smul_ov_i128",
                            _ => unreachable!(),
                        };
                        let pair = self.fresh("ov_pair");
                        let ov = self.fresh("ov_flag");
                        let ok_lbl = format!("chk_ok_{}", self.tmp_counter);
                        let fail_lbl = format!("chk_ov_{}", self.tmp_counter);
                        self.tmp_counter += 1;
                        out.push_str(&format!("  {pair} = call {{ i128, i1 }} @{callee}(i128 {l}, i128 {r})\n"));
                        out.push_str(&format!("  {res} = extractvalue {{ i128, i1 }} {pair}, 0\n"));
                        out.push_str(&format!("  {ov} = extractvalue {{ i128, i1 }} {pair}, 1\n"));
                        out.push_str(&format!("  br i1 {ov}, label %{fail_lbl}, label %{ok_lbl}\n"));
                        out.push_str(&format!("{fail_lbl}:\n  ret i64 11\n"));
                        out.push_str(&format!("{ok_lbl}:\n"));
                        match ty {
                            MirType::Uint(bits) | MirType::Amount { bits, .. } if *bits > 0 && *bits < 128 => {
                                self.emit_unsigned_range_check(out, &res, *bits, 11);
                            }
                            MirType::Int(bits) if *bits > 0 && *bits < 128 => {
                                self.emit_signed_range_check(out, &res, *bits, 11);
                            }
                            _ => {}
                        }
                    }
                    MirBinOp::Div | MirBinOp::Rem => {
                        let nz = self.fresh("nz");
                        let ok_lbl = format!("div_ok_{}", self.tmp_counter);
                        let fail_lbl = format!("div_zero_{}", self.tmp_counter);
                        self.tmp_counter += 1;
                        out.push_str(&format!("  {nz} = icmp ne i128 {r}, 0\n"));
                        out.push_str(&format!("  br i1 {nz}, label %{ok_lbl}, label %{fail_lbl}\n"));
                        out.push_str(&format!("{fail_lbl}:\n  ret i64 11\n"));
                        out.push_str(&format!("{ok_lbl}:\n"));
                        if is_signed_arith {
                            let is_min = self.fresh("is_smin");
                            let is_neg1 = self.fresh("is_neg1");
                            let is_ov = self.fresh("sdiv_ov");
                            let ok2_lbl = format!("sdiv_ok_{}", self.tmp_counter);
                            let ov_lbl = format!("sdiv_ov_{}", self.tmp_counter);
                            self.tmp_counter += 1;
                            out.push_str(&format!("  {is_min} = icmp eq i128 {l}, {}\n", i128::MIN));
                            out.push_str(&format!("  {is_neg1} = icmp eq i128 {r}, -1\n"));
                            out.push_str(&format!("  {is_ov} = and i1 {is_min}, {is_neg1}\n"));
                            out.push_str(&format!("  br i1 {is_ov}, label %{ov_lbl}, label %{ok2_lbl}\n"));
                            out.push_str(&format!("{ov_lbl}:\n  ret i64 11\n"));
                            out.push_str(&format!("{ok2_lbl}:\n"));
                            let helper = if *op == MirBinOp::Div { "zork_sdiv_i128" } else { "zork_srem_i128" };
                            out.push_str(&format!("  {res} = call i128 @{helper}(i128 {l}, i128 {r})\n"));
                            if let MirType::Int(bits) = ty {
                                if *bits > 0 && *bits < 128 {
                                    self.emit_signed_range_check(out, &res, *bits, 11);
                                }
                            }
                        } else {
                            let helper = if *op == MirBinOp::Div { "zork_udiv_i128" } else { "zork_urem_i128" };
                            out.push_str(&format!("  {res} = call i128 @{helper}(i128 {l}, i128 {r})\n"));
                            if let MirType::Uint(bits) | MirType::Amount { bits, .. } = ty {
                                if *bits > 0 && *bits < 128 {
                                    self.emit_unsigned_range_check(out, &res, *bits, 11);
                                }
                            }
                        }
                    }
                    MirBinOp::And | MirBinOp::Or => {
                        let lb = self.fresh("lbool");
                        let rb = self.fresh("rbool");
                        let comb = self.fresh("lcomb");
                        let instr = if *op == MirBinOp::And { "and" } else { "or" };
                        out.push_str(&format!("  {lb} = icmp ne i128 {l}, 0\n"));
                        out.push_str(&format!("  {rb} = icmp ne i128 {r}, 0\n"));
                        out.push_str(&format!("  {comb} = {instr} i1 {lb}, {rb}\n"));
                        out.push_str(&format!("  {res} = zext i1 {comb} to i128\n"));
                    }
                    MirBinOp::BitAnd => out.push_str(&format!("  {res} = and i128 {l}, {r}\n")),
                    MirBinOp::BitOr => out.push_str(&format!("  {res} = or i128 {l}, {r}\n")),
                    MirBinOp::BitXor => out.push_str(&format!("  {res} = xor i128 {l}, {r}\n")),
                    MirBinOp::Shl | MirBinOp::Shr => {
                        let helper = if *op == MirBinOp::Shl {
                            "@zork_shl_i128"
                        } else {
                            "@zork_lshr_i128"
                        };
                        out.push_str(&format!(
                            "  {res} = call i128 {helper}(i128 {l}, i128 {r})\n"
                        ));
                    }
                    MirBinOp::Eq | MirBinOp::NotEq | MirBinOp::Lt | MirBinOp::LtEq | MirBinOp::Gt | MirBinOp::GtEq => {
                        let mut handled_pk = false;
                        if matches!(op, MirBinOp::Eq | MirBinOp::NotEq) {
                            if (self.is_bytes_val(lhs) || self.is_bytes_val(rhs))
                                && self.bytes_tmp_a.is_some()
                                && self.bytes_tmp_b.is_some()
                            {
                                let ba = self.bytes_tmp_a.clone().unwrap();
                                let bb = self.bytes_tmp_b.clone().unwrap();
                                if let (Some((lp, ll)), Some((rp, rl))) = (
                                    self.lower_bytes_val(out, lhs, &ba),
                                    self.lower_bytes_val(out, rhs, &bb),
                                ) {
                                    let eq = self.fresh("by_eq");
                                    out.push_str(&format!(
                                        "  {eq} = call i1 @zork_bytes_eq(ptr {lp}, i64 {ll}, ptr {rp}, i64 {rl})\n"
                                    ));
                                    let res1 = if matches!(op, MirBinOp::Eq) {
                                        eq
                                    } else {
                                        let ne = self.fresh("by_ne");
                                        out.push_str(&format!("  {ne} = xor i1 {eq}, 1\n"));
                                        ne
                                    };
                                    out.push_str(&format!("  {res} = zext i1 {res1} to i128\n"));
                                    handled_pk = true;
                                }
                            }
                            if !handled_pk {
                            if let (Some(ta), Some(tb)) = (self.pk_tmp_a.clone(), self.pk_tmp_b.clone()) {
                                let is_zero_rhs = matches!(rhs, MirValue::Int(s) if parse_u128_lit(s) == 0);
                                let is_zero_lhs = matches!(lhs, MirValue::Int(s) if parse_u128_lit(s) == 0);
                                if self.is_address_val(lhs) && self.is_address_val(rhs) {
                                    if let (Some(lptr), Some(rptr)) = (
                                        self.lower_pubkey_ptr(out, lhs, &ta),
                                        self.lower_pubkey_ptr(out, rhs, &tb),
                                    ) {
                                        let eq = self.fresh("pk_eq");
                                        out.push_str(&format!("  {eq} = call i1 @zork_pubkey_eq(ptr {lptr}, ptr {rptr})\n"));
                                        let res1 = if matches!(op, MirBinOp::Eq) {
                                            eq
                                        } else {
                                            let ne = self.fresh("pk_ne");
                                            out.push_str(&format!("  {ne} = xor i1 {eq}, 1\n"));
                                            ne
                                        };
                                        out.push_str(&format!("  {res} = zext i1 {res1} to i128\n"));
                                        handled_pk = true;
                                    }
                                } else if is_zero_rhs && self.is_address_val(lhs) {
                                    if let Some(lptr) = self.lower_pubkey_ptr(out, lhs, &ta) {
                                        let z = self.fresh("pk_z");
                                        out.push_str(&format!("  {z} = call i1 @zork_pubkey_is_zero(ptr {lptr})\n"));
                                        let res1 = if matches!(op, MirBinOp::Eq) {
                                            z
                                        } else {
                                            let nz = self.fresh("pk_nz");
                                            out.push_str(&format!("  {nz} = xor i1 {z}, 1\n"));
                                            nz
                                        };
                                        out.push_str(&format!("  {res} = zext i1 {res1} to i128\n"));
                                        handled_pk = true;
                                    }
                                } else if is_zero_lhs && self.is_address_val(rhs) {
                                    if let Some(rptr) = self.lower_pubkey_ptr(out, rhs, &tb) {
                                        let z = self.fresh("pk_z");
                                        out.push_str(&format!("  {z} = call i1 @zork_pubkey_is_zero(ptr {rptr})\n"));
                                        let res1 = if matches!(op, MirBinOp::Eq) {
                                            z
                                        } else {
                                            let nz = self.fresh("pk_nz");
                                            out.push_str(&format!("  {nz} = xor i1 {z}, 1\n"));
                                            nz
                                        };
                                        out.push_str(&format!("  {res} = zext i1 {res1} to i128\n"));
                                        handled_pk = true;
                                    }
                                }
                            }
                            }
                        }
                        if !handled_pk {
                            let pred = match op {
                                MirBinOp::Eq => "eq",
                                MirBinOp::NotEq => "ne",
                                MirBinOp::Lt => if is_signed_cmp { "slt" } else { "ult" },
                                MirBinOp::LtEq => if is_signed_cmp { "sle" } else { "ule" },
                                MirBinOp::Gt => if is_signed_cmp { "sgt" } else { "ugt" },
                                MirBinOp::GtEq => if is_signed_cmp { "sge" } else { "uge" },
                                _ => unreachable!(),
                            };
                            let cmp = self.fresh("cmp");
                            out.push_str(&format!("  {cmp} = icmp {pred} i128 {l}, {r}\n"));
                            out.push_str(&format!("  {res} = zext i1 {cmp} to i128\n"));
                        }
                    }
                }
                if let Some(slot) = self.local_slots.get(dst).cloned() {
                    out.push_str(&format!("  store i128 {res}, ptr {slot}, align 1\n"));
                }
            }
            MirStmt::Mint { amount, to } => {
                let amt = self.lower_val(out, amount);
                let tk = self.lower_res_key(out, to);
                let bits_opt = self.resource_op_bits(to, amount);
                let cur = self.fresh("bal");
                let pair = self.fresh("mint_ov");
                let next = self.fresh("mint_next");
                let ov = self.fresh("mint_flag");
                let ok_lbl = format!("mint_ok_{}", self.tmp_counter);
                let fail_lbl = format!("mint_err_{}", self.tmp_counter);
                self.tmp_counter += 1;
                out.push_str(&format!("  {cur} = call i128 @zork_kv_get(ptr %data, i64 %data_len, i128 {tk})\n"));
                out.push_str(&format!("  {pair} = call {{ i128, i1 }} @llvm.uadd.with.overflow.i128(i128 {cur}, i128 {amt})\n"));
                out.push_str(&format!("  {next} = extractvalue {{ i128, i1 }} {pair}, 0\n"));
                out.push_str(&format!("  {ov} = extractvalue {{ i128, i1 }} {pair}, 1\n"));
                out.push_str(&format!("  br i1 {ov}, label %{fail_lbl}, label %{ok_lbl}\n"));
                out.push_str(&format!("{fail_lbl}:\n  ret i64 11\n"));
                out.push_str(&format!("{ok_lbl}:\n"));
                if let Some(bits) = bits_opt {
                    self.emit_unsigned_range_check(out, &next, bits, 11);
                }
                let rc = self.fresh("rc");
                out.push_str(&format!("  {rc} = call i64 @zork_kv_set(ptr %data, i64 %data_len, i128 {tk}, i128 {next})\n"));
                self.check_rc(out, &rc);
            }
            MirStmt::Burn { amount, from } => {
                let amt = self.lower_val(out, amount);
                let fk = self.lower_res_key(out, from);
                let cur = self.fresh("bal");
                let pair = self.fresh("burn_ov");
                let next = self.fresh("burn_next");
                let ov = self.fresh("burn_flag");
                let ok_lbl = format!("burn_ok_{}", self.tmp_counter);
                let fail_lbl = format!("burn_err_{}", self.tmp_counter);
                self.tmp_counter += 1;
                out.push_str(&format!("  {cur} = call i128 @zork_kv_get(ptr %data, i64 %data_len, i128 {fk})\n"));
                out.push_str(&format!("  {pair} = call {{ i128, i1 }} @llvm.usub.with.overflow.i128(i128 {cur}, i128 {amt})\n"));
                out.push_str(&format!("  {next} = extractvalue {{ i128, i1 }} {pair}, 0\n"));
                out.push_str(&format!("  {ov} = extractvalue {{ i128, i1 }} {pair}, 1\n"));
                out.push_str(&format!("  br i1 {ov}, label %{fail_lbl}, label %{ok_lbl}\n"));
                out.push_str(&format!("{fail_lbl}:\n  ret i64 11\n"));
                out.push_str(&format!("{ok_lbl}:\n"));
                let rc = self.fresh("rc");
                out.push_str(&format!("  {rc} = call i64 @zork_kv_set(ptr %data, i64 %data_len, i128 {fk}, i128 {next})\n"));
                self.check_rc(out, &rc);
            }
            MirStmt::Transfer { amount, from, to } => {
                let amt = self.lower_val(out, amount);
                let fk = self.lower_res_key(out, from);
                let tk = self.lower_res_key(out, to);
                let bits_opt = self
                    .resource_op_bits(to, amount)
                    .or_else(|| self.resource_op_bits(from, amount));
                let same = self.fresh("tr_same");
                let fcur = self.fresh("fbal");
                let fpair = self.fresh("tr_sub");
                let fnext = self.fresh("fnext");
                let fov = self.fresh("fov");
                let tcur = self.fresh("tbal");
                let tpair = self.fresh("tr_add");
                let tnext = self.fresh("tnext");
                let tov = self.fresh("tov");
                let do_lbl = format!("tr_do_{}", self.tmp_counter);
                let mid_lbl = format!("tr_mid_{}", self.tmp_counter);
                let ok_lbl = format!("tr_ok_{}", self.tmp_counter);
                let fail_lbl = format!("tr_err_{}", self.tmp_counter);
                let done_lbl = format!("tr_done_{}", self.tmp_counter);
                self.tmp_counter += 1;
                // Check sufficient balance even on self-transfer (matches EVM parity)
                out.push_str(&format!("  {fcur} = call i128 @zork_kv_get(ptr %data, i64 %data_len, i128 {fk})\n"));
                out.push_str(&format!("  {fpair} = call {{ i128, i1 }} @llvm.usub.with.overflow.i128(i128 {fcur}, i128 {amt})\n"));
                out.push_str(&format!("  {fnext} = extractvalue {{ i128, i1 }} {fpair}, 0\n"));
                out.push_str(&format!("  {fov} = extractvalue {{ i128, i1 }} {fpair}, 1\n"));
                out.push_str(&format!("  br i1 {fov}, label %{fail_lbl}, label %{do_lbl}\n"));
                out.push_str(&format!("{do_lbl}:\n"));
                out.push_str(&format!("  {same} = icmp eq i128 {fk}, {tk}\n"));
                out.push_str(&format!("  br i1 {same}, label %{done_lbl}, label %{mid_lbl}\n"));
                out.push_str(&format!("{mid_lbl}:\n"));
                out.push_str(&format!("  {tcur} = call i128 @zork_kv_get(ptr %data, i64 %data_len, i128 {tk})\n"));
                out.push_str(&format!("  {tpair} = call {{ i128, i1 }} @llvm.uadd.with.overflow.i128(i128 {tcur}, i128 {amt})\n"));
                out.push_str(&format!("  {tnext} = extractvalue {{ i128, i1 }} {tpair}, 0\n"));
                out.push_str(&format!("  {tov} = extractvalue {{ i128, i1 }} {tpair}, 1\n"));
                out.push_str(&format!("  br i1 {tov}, label %{fail_lbl}, label %{ok_lbl}\n"));
                out.push_str(&format!("{fail_lbl}:\n  ret i64 11\n"));
                out.push_str(&format!("{ok_lbl}:\n"));
                if let Some(bits) = bits_opt {
                    self.emit_unsigned_range_check(out, &tnext, bits, 11);
                }
                let rc1 = self.fresh("rc1");
                let rc2 = self.fresh("rc2");
                out.push_str(&format!("  {rc1} = call i64 @zork_kv_set(ptr %data, i64 %data_len, i128 {fk}, i128 {fnext})\n"));
                self.check_rc(out, &rc1);
                out.push_str(&format!("  {rc2} = call i64 @zork_kv_set(ptr %data, i64 %data_len, i128 {tk}, i128 {tnext})\n"));
                self.check_rc(out, &rc2);
                out.push_str(&format!("  br label %{done_lbl}\n"));
                out.push_str(&format!("{done_lbl}:\n"));
            }
            MirStmt::Emit { event_name, args } => {
                let (ptr_expr, len_expr, comment) = if let Some((sym, len)) = self.event_globals.get(event_name) {
                    (format!("ptr {sym}"), len.to_string(), String::new())
                } else {
                    ("ptr null".to_string(), "0".to_string(), format!(" ; event {event_name}"))
                };
                if self.sbf_v3_syscalls {
                    out.push_str(&format!(
                        "  call void inttoptr (i64 {SYSCALL_SOL_LOG} to ptr)({ptr_expr}, i64 {len_expr}){comment}\n"
                    ));
                } else {
                    out.push_str(&format!(
                        "  call void @sol_log_({ptr_expr}, i64 {len_expr}){comment}\n"
                    ));
                }
                for arg in args {
                    let bytes_pair = if let MirValue::Str(s) = arg {
                        self.str_globals
                            .get(s)
                            .map(|(sym, len)| (sym.clone(), len.to_string()))
                    } else if let Some(ba) = self.bytes_tmp_a.clone() {
                        self.lower_bytes_val(out, arg, &ba)
                    } else {
                        None
                    };
                    if let Some((bptr, blen)) = bytes_pair {
                        if self.sbf_v3_syscalls {
                            out.push_str(&format!(
                                "  call void inttoptr (i64 {SYSCALL_SOL_LOG} to ptr)(ptr {bptr}, i64 {blen})\n"
                            ));
                        } else {
                            out.push_str(&format!(
                                "  call void @sol_log_(ptr {bptr}, i64 {blen})\n"
                            ));
                        }
                    } else {
                        let arg_v = self.lower_val(out, arg);
                        out.push_str(&format!("  call void @zork_log_u128(i128 {arg_v})\n"));
                    }
                }
            }
            MirStmt::Destroy { target } => {
                let mut clear_key = None;
                let dk = if let MirValue::Local(name) = target {
                    if let Some(rec_type) = self.record_types.get(name).cloned() {
                        let dbase = const_hash_key_128(&format!("__destroyed.{rec_type}"));
                        let id_reg = self.lower_val(out, &MirValue::Local(name.clone()));
                        let dk = self.fresh("dkey");
                        out.push_str(&format!(
                            "  {dk} = call i128 @zork_hash_combine(i128 {dbase}, i128 {id_reg})\n"
                        ));
                        dk
                    } else {
                        let tk = self.lower_key(out, target);
                        let dbase = const_hash_key_128("__destroyed.field");
                        let dk = self.fresh("dkey");
                        out.push_str(&format!(
                            "  {dk} = call i128 @zork_hash_combine(i128 {dbase}, i128 {tk})\n"
                        ));
                        clear_key = Some(tk);
                        dk
                    }
                } else {
                    let tk = self.lower_key(out, target);
                    let dbase = const_hash_key_128("__destroyed.field");
                    let dk = self.fresh("dkey");
                    out.push_str(&format!(
                        "  {dk} = call i128 @zork_hash_combine(i128 {dbase}, i128 {tk})\n"
                    ));
                    clear_key = Some(tk);
                    dk
                };
                let cur = self.fresh("dcur");
                let ok = self.fresh("dok");
                let ok_lbl = format!("dest_ok_{}", self.tmp_counter);
                let fail_lbl = format!("dest_err_{}", self.tmp_counter);
                self.tmp_counter += 1;
                out.push_str(&format!("  {cur} = call i128 @zork_kv_get(ptr %data, i64 %data_len, i128 {dk})\n"));
                out.push_str(&format!("  {ok} = icmp eq i128 {cur}, 0\n"));
                out.push_str(&format!("  br i1 {ok}, label %{ok_lbl}, label %{fail_lbl}\n"));
                out.push_str(&format!("{fail_lbl}:\n  ret i64 12\n"));
                out.push_str(&format!("{ok_lbl}:\n"));
                let rc = self.fresh("rc");
                out.push_str(&format!("  {rc} = call i64 @zork_kv_set(ptr %data, i64 %data_len, i128 {dk}, i128 1)\n"));
                self.check_rc(out, &rc);
                if let Some(tk) = clear_key {
                    let rc2 = self.fresh("rc2");
                    out.push_str(&format!("  {rc2} = call i64 @zork_kv_set(ptr %data, i64 %data_len, i128 {tk}, i128 0)\n"));
                    self.check_rc(out, &rc2);
                }
            }
            MirStmt::Create { type_name } => {
                let ck = const_hash_key_128(&format!("__count.{type_name}"));
                let cur = self.fresh("cnt");
                let pair = self.fresh("cnt_ov");
                let next = self.fresh("cnt_next");
                let ov = self.fresh("cnt_flag");
                let ok_lbl = format!("cnt_ok_{}", self.tmp_counter);
                let fail_lbl = format!("cnt_err_{}", self.tmp_counter);
                self.tmp_counter += 1;
                let rc = self.fresh("rc");
                out.push_str(&format!("  {cur} = call i128 @zork_kv_get(ptr %data, i64 %data_len, i128 {ck})\n"));
                out.push_str(&format!("  {pair} = call {{ i128, i1 }} @llvm.uadd.with.overflow.i128(i128 {cur}, i128 1)\n"));
                out.push_str(&format!("  {next} = extractvalue {{ i128, i1 }} {pair}, 0\n"));
                out.push_str(&format!("  {ov} = extractvalue {{ i128, i1 }} {pair}, 1\n"));
                out.push_str(&format!("  br i1 {ov}, label %{fail_lbl}, label %{ok_lbl}\n"));
                out.push_str(&format!("{fail_lbl}:\n  ret i64 11\n"));
                out.push_str(&format!("{ok_lbl}:\n"));
                out.push_str(&format!("  {rc} = call i64 @zork_kv_set(ptr %data, i64 %data_len, i128 {ck}, i128 {next})\n"));
                self.check_rc(out, &rc);
            }
            MirStmt::ExternalCall { target, args, .. } => {
                let lowered_args: Vec<String> = args.iter().map(|a| self.lower_val(out, a)).collect();
                let t = target.as_str();
                if t == "external_hook" {
                    out.push_str("  ; abstract hook: external_hook\n");
                } else if t == "system_create_account" || t == "SystemProgram::create_account" {
                    let lamports = lowered_args.first().map(String::as_str).unwrap_or("0");
                    let space = lowered_args.get(1).map(String::as_str).unwrap_or("0");
                    self.emit_unsigned_range_check(out, lamports, 64, 11);
                    self.emit_unsigned_range_check(out, space, 64, 11);
                    let lam64 = self.fresh("sys_lam");
                    let sp64 = self.fresh("sys_sp");
                    let rc = self.fresh("cpi_rc");
                    out.push_str(&format!("  {lam64} = trunc i128 {lamports} to i64\n"));
                    out.push_str(&format!("  {sp64} = trunc i128 {space} to i64\n"));
                    if let Some(owner_idx_v) = lowered_args.get(2) {
                        let oi64 = self.fresh("sys_oi");
                        let oi_ok = self.fresh("sys_oi_ok");
                        let n = self.tmp_counter;
                        self.tmp_counter += 1;
                        let lb_ok = format!("sys_oi_go_{n}");
                        let lb_bad = format!("sys_oi_bad_{n}");
                        let lb_cont = format!("sys_oi_done_{n}");
                        let off = self.fresh("sys_ooff");
                        let ainfo = self.fresh("sys_oinfo");
                        let okey = self.fresh("sys_okey");
                        out.push_str(&format!("  {oi64} = trunc i128 {owner_idx_v} to i64\n"));
                        out.push_str(&format!("  {oi_ok} = icmp ult i64 {oi64}, %num_accounts\n"));
                        out.push_str(&format!("  br i1 {oi_ok}, label %{lb_ok}, label %{lb_bad}\n"));
                        out.push_str(&format!("{lb_bad}:\n  ret i64 1\n"));
                        out.push_str(&format!("{lb_ok}:\n"));
                        out.push_str(&format!("  {off} = mul i64 {oi64}, 56\n"));
                        out.push_str(&format!("  {ainfo} = getelementptr i8, ptr %acct_infos, i64 {off}\n"));
                        out.push_str(&format!("  {okey} = load ptr, ptr {ainfo}, align 8\n"));
                        out.push_str(&format!(
                            "  {rc} = call i64 @zork_system_create_account(ptr %acct_infos, i64 %num_accounts, i64 {lam64}, i64 {sp64}, ptr {okey}, ptr %program_id)\n"
                        ));
                        self.check_rc(out, &rc);
                        out.push_str(&format!("  br label %{lb_cont}\n{lb_cont}:\n"));
                    } else {
                        out.push_str(&format!(
                            "  {rc} = call i64 @zork_system_create_account(ptr %acct_infos, i64 %num_accounts, i64 {lam64}, i64 {sp64}, ptr %program_id, ptr %program_id)\n"
                        ));
                        self.check_rc(out, &rc);
                    }
                } else if t == "spl_initialize_mint" || t == "SplToken::initialize_mint" {
                    let dec = lowered_args.first().map(String::as_str).unwrap_or("0");
                    self.emit_unsigned_range_check(out, dec, 8, 11);
                    let dec8 = self.fresh("spl_dec");
                    let has4 = self.fresh("spl_has4");
                    let n = self.tmp_counter;
                    self.tmp_counter += 1;
                    let lb_a3 = format!("spl_ma_a3_{n}");
                    let lb_def = format!("spl_ma_def_{n}");
                    let lb_go = format!("spl_ma_go_{n}");
                    let a3p = self.fresh("spl_a3p");
                    let a3k = self.fresh("spl_a3k");
                    let ma = self.fresh("spl_ma");
                    let rc = self.fresh("cpi_rc");
                    out.push_str(&format!("  {dec8} = trunc i128 {dec} to i8\n"));
                    out.push_str(&format!("  {has4} = icmp sge i64 %num_accounts, 4\n"));
                    out.push_str(&format!("  br i1 {has4}, label %{lb_a3}, label %{lb_def}\n"));
                    out.push_str(&format!("{lb_a3}:\n"));
                    out.push_str(&format!("  {a3p} = getelementptr i8, ptr %acct_infos, i64 168\n"));
                    out.push_str(&format!("  {a3k} = load ptr, ptr {a3p}, align 8\n"));
                    out.push_str(&format!("  br label %{lb_go}\n"));
                    out.push_str(&format!("{lb_def}:\n  br label %{lb_go}\n"));
                    out.push_str(&format!("{lb_go}:\n"));
                    out.push_str(&format!("  {ma} = phi ptr [ {a3k}, %{lb_a3} ], [ %program_id, %{lb_def} ]\n"));
                    out.push_str(&format!(
                        "  {rc} = call i64 @zork_spl_initialize_mint(ptr %acct_infos, i64 %num_accounts, i8 {dec8}, ptr {ma})\n"
                    ));
                    self.check_rc(out, &rc);
                } else if t == "spl_mint_to" || t == "SplToken::mint_to" {
                    let amt = lowered_args.first().map(String::as_str).unwrap_or("0");
                    self.emit_unsigned_range_check(out, amt, 64, 11);
                    let amt64 = self.fresh("spl_amt");
                    let rc = self.fresh("cpi_rc");
                    out.push_str(&format!("  {amt64} = trunc i128 {amt} to i64\n"));
                    out.push_str(&format!(
                        "  {rc} = call i64 @zork_spl_mint_to(ptr %acct_infos, i64 %num_accounts, i64 {amt64}, ptr %program_id)\n"
                    ));
                    self.check_rc(out, &rc);
                } else if t == "spl_transfer" || t == "SplToken::transfer" {
                    let amt = lowered_args.first().map(String::as_str).unwrap_or("0");
                    self.emit_unsigned_range_check(out, amt, 64, 11);
                    let amt64 = self.fresh("spl_amt");
                    let rc = self.fresh("cpi_rc");
                    out.push_str(&format!("  {amt64} = trunc i128 {amt} to i64\n"));
                    out.push_str(&format!(
                        "  {rc} = call i64 @zork_spl_transfer(ptr %acct_infos, i64 %num_accounts, i64 {amt64}, ptr %program_id)\n"
                    ));
                    self.check_rc(out, &rc);
                } else if t == "spl_burn" || t == "SplToken::burn" {
                    let amt = lowered_args.first().map(String::as_str).unwrap_or("0");
                    self.emit_unsigned_range_check(out, amt, 64, 11);
                    let amt64 = self.fresh("spl_amt");
                    let rc = self.fresh("cpi_rc");
                    out.push_str(&format!("  {amt64} = trunc i128 {amt} to i64\n"));
                    out.push_str(&format!(
                        "  {rc} = call i64 @zork_spl_burn(ptr %acct_infos, i64 %num_accounts, i64 {amt64}, ptr %program_id)\n"
                    ));
                    self.check_rc(out, &rc);
                } else if t == "require_owner" || t == "check_owner" {
                    let ai_v = lowered_args.first().map(String::as_str).unwrap_or("2");
                    let pi_v = lowered_args.get(1).map(String::as_str).unwrap_or("1");
                    let ai64 = self.fresh("own_ai");
                    let pi64 = self.fresh("own_pi");
                    let rc = self.fresh("own_rc");
                    out.push_str(&format!("  {ai64} = trunc i128 {ai_v} to i64\n"));
                    out.push_str(&format!("  {pi64} = trunc i128 {pi_v} to i64\n"));
                    out.push_str(&format!(
                        "  {rc} = call i64 @zork_require_owner(ptr %acct_infos, i64 %num_accounts, i64 {ai64}, i64 {pi64})\n"
                    ));
                    self.check_rc(out, &rc);
                } else {
                    // Real cross-program invocation via sol_invoke_signed_c:
                    // args[0] = target discriminant (u8),
                    // args[1..] = Address args as 32 raw pubkey bytes, others as 16-byte LE u128.
                    let ix_buf = self
                        .cpi_ix_slot
                        .clone()
                        .expect("cpi_ix_slot pre-allocated in entry block");
                    out.push_str(&format!("  ; CPI: {target} via sol_invoke_signed_c\n"));
                    if let Some(disc_val) = lowered_args.first() {
                        let disc8 = self.fresh("cpi_disc");
                        out.push_str(&format!("  {disc8} = trunc i128 {disc_val} to i8\n"));
                        out.push_str(&format!("  store i8 {disc8}, ptr {ix_buf}, align 1\n"));
                    } else {
                        out.push_str(&format!("  store i8 0, ptr {ix_buf}, align 1\n"));
                    }
                    let mut off: usize = 1;
                    for (mval, arg_val) in args.iter().zip(lowered_args.iter()).skip(1).take(15) {
                        let aptr = self.fresh("cpi_aptr");
                        out.push_str(&format!("  {aptr} = getelementptr i8, ptr {ix_buf}, i64 {off}\n"));
                        if self.is_address_val(mval) {
                            if let Some(ta) = self.pk_tmp_a.clone() {
                                if let Some(pk_ptr) = self.lower_pubkey_ptr(out, mval, &ta) {
                                    out.push_str(&format!("  call void @zork_copy_pubkey32(ptr {aptr}, ptr {pk_ptr})\n"));
                                    off += 32;
                                    continue;
                                }
                            }
                        }
                        out.push_str(&format!("  store i128 {arg_val}, ptr {aptr}, align 1\n"));
                        off += 16;
                    }
                    let ix_len = off;
                    let rc = self.fresh("cpi_rc");
                    out.push_str(&format!(
                        "  {rc} = call i64 @zork_cpi_invoke_zork(ptr %acct_infos, i64 %num_accounts, ptr %program_id, ptr {ix_buf}, i64 {ix_len})\n"
                    ));
                    self.check_rc(out, &rc);
                }
            }
        }
    }

    fn prepare_slots(&mut self, out: &mut String, func: &MirFunction) {
        let has_ret_val = func
            .blocks
            .iter()
            .any(|bb| matches!(bb.terminator, MirTerminator::Return(Some(_))));
        if has_ret_val {
            let slot = self.fresh("ret_slot");
            out.push_str(&format!("  {slot} = alloca i128, align 1\n"));
            self.ret_slot = Some(slot);
            if matches!(self.ret_ty, MirType::Address) {
                let pslot = self.fresh("ret_pk_slot");
                out.push_str(&format!("  {pslot} = alloca [32 x i8], align 1\n"));
                self.ret_pk_slot = Some(pslot);
            }
        }
        let ti = FunctionTypeInfo {
            record_types: &self.record_types,
            var_types: self.var_types.clone(),
            field_types: &self.field_types,
        };
        let needs_bytes = func_has_bytes_ops(func, &ti);
        if needs_bytes {
            let ba = self.fresh("bytes_tmp_a");
            let bb = self.fresh("bytes_tmp_b");
            let rb = self.fresh("ret_bytes_slot");
            out.push_str(&format!("  {ba} = alloca [{MAX_BYTES_LEN} x i8], align 1\n"));
            out.push_str(&format!("  {bb} = alloca [{MAX_BYTES_LEN} x i8], align 1\n"));
            out.push_str(&format!("  {rb} = alloca [{} x i8], align 1\n", MAX_BYTES_LEN + 4));
            if func_has_dynamic_params(func) {
                out.push_str("  %ix_off_slot = alloca i64, align 1\n");
            }
            self.bytes_tmp_a = Some(ba);
            self.bytes_tmp_b = Some(bb);
            self.ret_bytes_slot = Some(rb);
        }
        let pk_a = self.fresh("pk_tmp_a");
        let pk_b = self.fresh("pk_tmp_b");
        let pk_auth = self.fresh("pk_auth_slot");
        out.push_str(&format!("  {pk_a} = alloca [32 x i8], align 1\n"));
        out.push_str(&format!("  {pk_b} = alloca [32 x i8], align 1\n"));
        out.push_str(&format!("  {pk_auth} = alloca [32 x i8], align 1\n"));
        self.pk_tmp_a = Some(pk_a);
        self.pk_tmp_b = Some(pk_b);
        self.pk_auth_slot = Some(pk_auth);
        if func_has_external_call(func) {
            let slot = self.fresh("cpi_ix_buf");
            out.push_str(&format!("  {slot} = alloca [256 x i8], align 1\n"));
            self.cpi_ix_slot = Some(slot);
        }
        let locals = collect_local_vars(func);
        for name in locals {
            let slot = self.fresh("var");
            out.push_str(&format!("  {slot} = alloca i128, align 1\n"));
            out.push_str(&format!("  store i128 0, ptr {slot}, align 1\n"));
            self.local_slots.insert(name.clone(), slot);
            if matches!(self.var_types.get(&name), Some(MirType::Address)) {
                let pk_slot = self.fresh("var_pk");
                out.push_str(&format!("  {pk_slot} = alloca [32 x i8], align 1\n"));
                out.push_str(&format!("  call void @zork_zero_pubkey32(ptr {pk_slot})\n"));
                self.local_pk_slots.insert(name.clone(), pk_slot);
            }
            if matches!(self.var_types.get(&name), Some(MirType::String | MirType::Bytes)) {
                let buf_slot = self.fresh("var_bytes");
                let len_slot = self.fresh("var_blen");
                out.push_str(&format!("  {buf_slot} = alloca [{MAX_BYTES_LEN} x i8], align 1\n"));
                out.push_str(&format!("  {len_slot} = alloca i64, align 1\n"));
                out.push_str(&format!("  store i64 0, ptr {len_slot}, align 1\n"));
                self.local_bytes_slots.insert(name, (buf_slot, len_slot));
            }
        }
    }

    fn decode_params(&mut self, out: &mut String, func: &MirFunction, tag: &str) {
        if func.params.is_empty() {
            return;
        }
        let first_rec_is_pda = func
            .params
            .iter()
            .find_map(|(_, ty, _)| match ty {
                MirType::Record(r) => Some(self.seeded_records.contains(r)),
                _ => None,
            })
            .unwrap_or(false);
        let rec_base: i64 = if first_rec_is_pda { 0 } else { 1 };
        let min_accounts = func
            .params
            .iter()
            .filter_map(|(_, ty, _)| match ty {
                MirType::Record(r) => Some(r),
                _ => None,
            })
            .enumerate()
            .filter(|(_, r)| !self.singleton_records.contains(*r))
            .map(|(rec_idx, _)| rec_base + (rec_idx as i64) + 1)
            .max()
            .unwrap_or(0);
        if min_accounts > 0 {
            let accts_ok = self.fresh("accts_ok");
            let ok_lbl = format!("accts_pass_{tag}");
            let fail_lbl = format!("accts_err_{tag}");
            out.push_str(&format!(
                "  {accts_ok} = icmp sge i64 %num_accounts, {min_accounts}\n"
            ));
            out.push_str(&format!("  br i1 {accts_ok}, label %{ok_lbl}, label %{fail_lbl}\n"));
            out.push_str(&format!("{fail_lbl}:\n  ret i64 1\n"));
            out.push_str(&format!("{ok_lbl}:\n"));
        }
        if func_has_dynamic_params(func) {
            let ok0 = self.fresh("ix_ok0");
            let ok0_lbl = format!("ix_pass0_{tag}");
            let fail0_lbl = format!("ix_err0_{tag}");
            out.push_str(&format!("  {ok0} = icmp sge i64 %ix_len, 1\n"));
            out.push_str(&format!("  br i1 {ok0}, label %{ok0_lbl}, label %{fail0_lbl}\n"));
            out.push_str(&format!("{fail0_lbl}:\n  ret i64 9\n"));
            out.push_str(&format!("{ok0_lbl}:\n"));
            let off_slot = "%ix_off_slot".to_string();
            out.push_str(&format!("  store i64 1, ptr {off_slot}, align 1\n"));
            let mut rec_idx: i64 = 0;
            for (name, pty, _) in &func.params {
                match pty {
                    MirType::Record(rec_name) => {
                        if let Some(slot) = self.local_slots.get(name).cloned() {
                            if self.singleton_records.contains(rec_name) {
                                out.push_str(&format!("  store i128 0, ptr {slot}, align 1\n"));
                            } else {
                                let acct_off = (rec_base + rec_idx) * 56;
                                let ap = self.fresh("rec_ai");
                                let ak = self.fresh("rec_pk");
                                let ah = self.fresh("rec_h");
                                out.push_str(&format!("  {ap} = getelementptr i8, ptr %acct_infos, i64 {acct_off}\n"));
                                out.push_str(&format!("  {ak} = load ptr, ptr {ap}, align 8\n"));
                                out.push_str(&format!("  {ah} = call i128 @zork_hash_pubkey(ptr {ak})\n"));
                                out.push_str(&format!("  store i128 {ah}, ptr {slot}, align 1\n"));
                            }
                        }
                        rec_idx += 1;
                    }
                    MirType::String | MirType::Bytes => {
                        let (bslot, lslot) = self
                            .local_bytes_slots
                            .get(name)
                            .cloned()
                            .expect("bytes local slot missing");
                        let rc = self.fresh("brc");
                        out.push_str(&format!(
                            "  {rc} = call i64 @zork_read_arg_bytes(ptr %ix_data, i64 %ix_len, ptr {off_slot}, ptr {bslot}, ptr {lslot})\n"
                        ));
                        self.check_rc(out, &rc);
                        if let Some(slot) = self.local_slots.get(name).cloned() {
                            let lv = self.fresh("blen_v");
                            let lz = self.fresh("blen_z");
                            out.push_str(&format!("  {lv} = load i64, ptr {lslot}, align 1\n"));
                            out.push_str(&format!("  {lz} = zext i64 {lv} to i128\n"));
                            out.push_str(&format!("  store i128 {lz}, ptr {slot}, align 1\n"));
                        }
                    }
                    MirType::Address => {
                        let cur = self.fresh("cur_off");
                        let end = self.fresh("end_off");
                        let ov_pair = self.fresh("off_ov");
                        let ov = self.fresh("off_ovf");
                        let inb = self.fresh("off_inb");
                        let bad = self.fresh("off_bad");
                        let aok = format!("daddr_ok_{}", self.tmp_counter);
                        let afail = format!("daddr_err_{}", self.tmp_counter);
                        self.tmp_counter += 1;
                        out.push_str(&format!("  {cur} = load i64, ptr {off_slot}, align 1\n"));
                        out.push_str(&format!("  {ov_pair} = call {{ i64, i1 }} @llvm.uadd.with.overflow.i64(i64 {cur}, i64 32)\n"));
                        out.push_str(&format!("  {end} = extractvalue {{ i64, i1 }} {ov_pair}, 0\n"));
                        out.push_str(&format!("  {ov} = extractvalue {{ i64, i1 }} {ov_pair}, 1\n"));
                        out.push_str(&format!("  {inb} = icmp ugt i64 {end}, %ix_len\n"));
                        out.push_str(&format!("  {bad} = or i1 {ov}, {inb}\n"));
                        out.push_str(&format!("  br i1 {bad}, label %{afail}, label %{aok}\n"));
                        out.push_str(&format!("{afail}:\n  ret i64 9\n"));
                        out.push_str(&format!("{aok}:\n"));
                        let aptr = self.fresh("arg_ptr");
                        out.push_str(&format!("  {aptr} = getelementptr i8, ptr %ix_data, i64 {cur}\n"));
                        out.push_str(&format!("  store i64 {end}, ptr {off_slot}, align 1\n"));
                        if let Some(slot) = self.local_slots.get(name).cloned() {
                            let pk_slot = self.local_pk_slots.get(name).cloned().expect("address pk slot missing");
                            out.push_str(&format!("  call void @zork_copy_pubkey32(ptr {pk_slot}, ptr {aptr})\n"));
                            if self.is_init {
                                let is_z = self.fresh("addr_z");
                                let zok = format!("addr_ok_{}", self.tmp_counter);
                                let zfail = format!("addr_zero_{}", self.tmp_counter);
                                self.tmp_counter += 1;
                                out.push_str(&format!("  {is_z} = call i1 @zork_pubkey_is_zero(ptr {pk_slot})\n"));
                                out.push_str(&format!("  br i1 {is_z}, label %{zfail}, label %{zok}\n"));
                                out.push_str(&format!("{zfail}:\n  ret i64 17\n"));
                                out.push_str(&format!("{zok}:\n"));
                            }
                            let ph = self.fresh("addr_h");
                            out.push_str(&format!("  {ph} = call i128 @zork_hash_pubkey(ptr {pk_slot})\n"));
                            out.push_str(&format!("  store i128 {ph}, ptr {slot}, align 1\n"));
                        }
                    }
                    _ => {
                        let cur = self.fresh("cur_off");
                        let end = self.fresh("end_off");
                        let ov_pair = self.fresh("off_ov");
                        let ov = self.fresh("off_ovf");
                        let inb = self.fresh("off_inb");
                        let bad = self.fresh("off_bad");
                        let aok = format!("dsc_ok_{}", self.tmp_counter);
                        let afail = format!("dsc_err_{}", self.tmp_counter);
                        self.tmp_counter += 1;
                        out.push_str(&format!("  {cur} = load i64, ptr {off_slot}, align 1\n"));
                        out.push_str(&format!("  {ov_pair} = call {{ i64, i1 }} @llvm.uadd.with.overflow.i64(i64 {cur}, i64 16)\n"));
                        out.push_str(&format!("  {end} = extractvalue {{ i64, i1 }} {ov_pair}, 0\n"));
                        out.push_str(&format!("  {ov} = extractvalue {{ i64, i1 }} {ov_pair}, 1\n"));
                        out.push_str(&format!("  {inb} = icmp ugt i64 {end}, %ix_len\n"));
                        out.push_str(&format!("  {bad} = or i1 {ov}, {inb}\n"));
                        out.push_str(&format!("  br i1 {bad}, label %{afail}, label %{aok}\n"));
                        out.push_str(&format!("{afail}:\n  ret i64 9\n"));
                        out.push_str(&format!("{aok}:\n"));
                        let aptr = self.fresh("arg_ptr");
                        out.push_str(&format!("  {aptr} = getelementptr i8, ptr %ix_data, i64 {cur}\n"));
                        out.push_str(&format!("  store i64 {end}, ptr {off_slot}, align 1\n"));
                        if let Some(slot) = self.local_slots.get(name).cloned() {
                            let aval = self.fresh("arg_val");
                            out.push_str(&format!("  {aval} = load i128, ptr {aptr}, align 1\n"));
                            match pty {
                                MirType::Bool => {
                                    self.emit_unsigned_range_check(out, &aval, 1, 9);
                                }
                                MirType::Uint(bits) | MirType::Amount { bits, .. } if *bits > 0 && *bits < 128 => {
                                    self.emit_unsigned_range_check(out, &aval, *bits, 9);
                                }
                                MirType::Int(bits) if *bits > 0 && *bits < 128 => {
                                    self.emit_signed_range_check(out, &aval, *bits, 9);
                                }
                                _ => {}
                            }
                            out.push_str(&format!("  store i128 {aval}, ptr {slot}, align 1\n"));
                        }
                    }
                }
            }
            return;
        }
        let min_ix_len: usize = 1 + func.params.iter().map(|(_, ty, _)| param_wire_size(ty)).sum::<usize>();
        let ok = self.fresh("ix_ok");
        let ok_lbl = format!("ix_pass_{tag}");
        let fail_lbl = format!("ix_err_{tag}");
        out.push_str(&format!("  {ok} = icmp sge i64 %ix_len, {min_ix_len}\n"));
        out.push_str(&format!("  br i1 {ok}, label %{ok_lbl}, label %{fail_lbl}\n"));
        out.push_str(&format!("{fail_lbl}:\n  ret i64 9\n"));
        out.push_str(&format!("{ok_lbl}:\n"));
        let mut off: usize = 1;
        let mut rec_idx: i64 = 0;
        for (name, pty, _) in &func.params {
            if let MirType::Record(rec_name) = pty {
                if let Some(slot) = self.local_slots.get(name).cloned() {
                    if self.singleton_records.contains(rec_name) {
                        out.push_str(&format!("  store i128 0, ptr {slot}, align 1\n"));
                    } else {
                        let acct_off = (rec_base + rec_idx) * 56;
                        let ap = self.fresh("rec_ai");
                        let ak = self.fresh("rec_pk");
                        let ah = self.fresh("rec_h");
                        out.push_str(&format!("  {ap} = getelementptr i8, ptr %acct_infos, i64 {acct_off}\n"));
                        out.push_str(&format!("  {ak} = load ptr, ptr {ap}, align 8\n"));
                        out.push_str(&format!("  {ah} = call i128 @zork_hash_pubkey(ptr {ak})\n"));
                        out.push_str(&format!("  store i128 {ah}, ptr {slot}, align 1\n"));
                    }
                }
                rec_idx += 1;
                continue;
            }
            if let Some(slot) = self.local_slots.get(name).cloned() {
                let aptr = self.fresh("arg_ptr");
                out.push_str(&format!(
                    "  {aptr} = getelementptr i8, ptr %ix_data, i64 {off}\n"
                ));
                if matches!(pty, MirType::Address) {
                    let pk_slot = self.local_pk_slots.get(name).cloned().expect("address pk slot missing");
                    out.push_str(&format!("  call void @zork_copy_pubkey32(ptr {pk_slot}, ptr {aptr})\n"));
                    if self.is_init {
                        let is_z = self.fresh("addr_z");
                        let aok = format!("addr_ok_{}", self.tmp_counter);
                        let afail = format!("addr_zero_{}", self.tmp_counter);
                        self.tmp_counter += 1;
                        out.push_str(&format!("  {is_z} = call i1 @zork_pubkey_is_zero(ptr {pk_slot})\n"));
                        out.push_str(&format!("  br i1 {is_z}, label %{afail}, label %{aok}\n"));
                        out.push_str(&format!("{afail}:\n  ret i64 17\n"));
                        out.push_str(&format!("{aok}:\n"));
                    }
                    let ph = self.fresh("addr_h");
                    out.push_str(&format!("  {ph} = call i128 @zork_hash_pubkey(ptr {pk_slot})\n"));
                    out.push_str(&format!("  store i128 {ph}, ptr {slot}, align 1\n"));
                } else {
                    let aval = self.fresh("arg_val");
                    out.push_str(&format!("  {aval} = load i128, ptr {aptr}, align 1\n"));
                    match pty {
                        MirType::Bool => {
                            self.emit_unsigned_range_check(out, &aval, 1, 9);
                        }
                        MirType::Uint(bits) | MirType::Amount { bits, .. } if *bits > 0 && *bits < 128 => {
                            self.emit_unsigned_range_check(out, &aval, *bits, 9);
                        }
                        MirType::Int(bits) if *bits > 0 && *bits < 128 => {
                            self.emit_signed_range_check(out, &aval, *bits, 9);
                        }
                        _ => {}
                    }
                    out.push_str(&format!("  store i128 {aval}, ptr {slot}, align 1\n"));
                }
            }
            off += param_wire_size(pty);
        }
    }

    fn lower_terminator(&mut self, out: &mut String, term: &MirTerminator) {
        match term {
            MirTerminator::Return(Some(val)) => {
                if is_bytes_type(&self.ret_ty) || self.is_bytes_val(val) {
                    if let (Some(rbslot), Some(ba)) = (self.ret_bytes_slot.clone(), self.bytes_tmp_a.clone()) {
                        if let Some((src_ptr, src_len)) = self.lower_bytes_val(out, val, &ba) {
                            if self.is_init {
                                let irc = self.fresh("init_rc");
                                out.push_str(&format!(
                                    "  {irc} = call i64 @zork_kv_set(ptr %data, i64 %data_len, i128 {INIT_KEY}, i128 1)\n"
                                ));
                                self.check_rc(out, &irc);
                            }
                            let tot = self.fresh("ret_tot");
                            let len32 = self.fresh("ret_l32");
                            let pay_ptr = self.fresh("ret_pay");
                            out.push_str(&format!("  {len32} = trunc i64 {src_len} to i32\n"));
                            out.push_str(&format!("  store i32 {len32}, ptr {rbslot}, align 1\n"));
                            out.push_str(&format!("  {pay_ptr} = getelementptr i8, ptr {rbslot}, i64 4\n"));
                            out.push_str(&format!(
                                "  call void @zork_copy_bytes(ptr {pay_ptr}, ptr {src_ptr}, i64 {src_len})\n"
                            ));
                            out.push_str(&format!("  {tot} = add i64 {src_len}, 4\n"));
                            if self.sbf_v3_syscalls {
                                out.push_str(&format!(
                                    "  call void inttoptr (i64 {SYSCALL_SOL_SET_RETURN_DATA} to ptr)(ptr {rbslot}, i64 {tot})\n"
                                ));
                            } else {
                                out.push_str(&format!("  call void @sol_set_return_data(ptr {rbslot}, i64 {tot})\n"));
                            }
                            out.push_str("  ret i64 0\n");
                            return;
                        }
                    }
                }
                if matches!(self.ret_ty, MirType::Address) || self.is_address_val(val) {
                    if let (Some(pslot), Some(ta)) = (self.ret_pk_slot.clone(), self.pk_tmp_a.clone()) {
                        if let Some(src_ptr) = self.lower_pubkey_ptr(out, val, &ta) {
                            if self.is_init {
                                let irc = self.fresh("init_rc");
                                out.push_str(&format!(
                                    "  {irc} = call i64 @zork_kv_set(ptr %data, i64 %data_len, i128 {INIT_KEY}, i128 1)\n"
                                ));
                                self.check_rc(out, &irc);
                            }
                            out.push_str(&format!("  call void @zork_copy_pubkey32(ptr {pslot}, ptr {src_ptr})\n"));
                            if self.sbf_v3_syscalls {
                                out.push_str(&format!(
                                    "  call void inttoptr (i64 {SYSCALL_SOL_SET_RETURN_DATA} to ptr)(ptr {pslot}, i64 32)\n"
                                ));
                            } else {
                                out.push_str(&format!("  call void @sol_set_return_data(ptr {pslot}, i64 32)\n"));
                            }
                            out.push_str("  ret i64 0\n");
                            return;
                        }
                    }
                }
                let vv = self.lower_val(out, val);
                if self.is_init {
                    let irc = self.fresh("init_rc");
                    out.push_str(&format!(
                        "  {irc} = call i64 @zork_kv_set(ptr %data, i64 %data_len, i128 {INIT_KEY}, i128 1)\n"
                    ));
                    self.check_rc(out, &irc);
                }
                let slot = self.ret_slot.clone().unwrap_or_else(|| {
                    let s = self.fresh("ret_slot");
                    out.push_str(&format!("  {s} = alloca i128, align 1\n"));
                    s
                });
                out.push_str(&format!("  store i128 {vv}, ptr {slot}, align 1\n"));
                if self.sbf_v3_syscalls {
                    out.push_str(&format!(
                        "  call void inttoptr (i64 {SYSCALL_SOL_SET_RETURN_DATA} to ptr)(ptr {slot}, i64 16)\n"
                    ));
                } else {
                    out.push_str(&format!("  call void @sol_set_return_data(ptr {slot}, i64 16)\n"));
                }
                out.push_str("  ret i64 0\n");
            }
            MirTerminator::Return(None) => {
                if self.is_init {
                    let irc = self.fresh("init_rc");
                    out.push_str(&format!(
                        "  {irc} = call i64 @zork_kv_set(ptr %data, i64 %data_len, i128 {INIT_KEY}, i128 1)\n"
                    ));
                    self.check_rc(out, &irc);
                }
                out.push_str("  ret i64 0\n");
            }
            MirTerminator::Jump(next) => {
                out.push_str(&format!("  br label %bb_{next}\n"));
            }
            MirTerminator::Branch { cond, then_bb, else_bb } => {
                let cv = self.lower_val(out, cond);
                let b = self.fresh("br_cond");
                out.push_str(&format!("  {b} = icmp ne i128 {cv}, 0\n"));
                out.push_str(&format!("  br i1 {b}, label %bb_{then_bb}, label %bb_{else_bb}\n"));
            }
            MirTerminator::Revert(_) => {
                out.push_str("  ret i64 12\n");
            }
            MirTerminator::RevertError(err_ref) => {
                if let Some(&code) = self.error_codes.get(&err_ref.name) {
                    self.emit_error_log(out, &err_ref.name);
                    out.push_str(&format!("  ret i64 {code}\n"));
                } else {
                    out.push_str("  ret i64 12\n");
                }
            }
        }
    }

    fn lower_blocks(&mut self, out: &mut String, blocks: &[MirBlock]) {
        if blocks.is_empty() {
            if self.is_init {
                let irc = self.fresh("init_rc");
                out.push_str(&format!(
                    "  {irc} = call i64 @zork_kv_set(ptr %data, i64 %data_len, i128 {INIT_KEY}, i128 1)\n"
                ));
                self.check_rc(out, &irc);
            }
            out.push_str("  ret i64 0\n");
            return;
        }
        out.push_str(&format!("  br label %bb_{}\n", blocks[0].id));
        for bb in blocks {
            out.push_str(&format!("bb_{}:\n", bb.id));
            for stmt in &bb.stmts {
                self.lower_stmt(out, stmt);
            }
            self.lower_terminator(out, &bb.terminator);
        }
    }
}

/// Lowers a typed `MirModule` into valid Solana SBF LLVM IR (`sbf-solana-solana`).
///
/// Emits self-contained `nounwind` SBF LLVM IR with full parity to `emit_sbf_rust_crate`:
/// - Account deserialization, signer pubkey hashing, writable/owner checks, and direct `%caller`/`%signers` passing
/// - Open-addressed 32-byte KV store (`@zork_kv_get`/`@zork_kv_set`) with `INIT_KEY`/`OWNER_KEY` lifecycle
/// - Self-contained 128-bit division/remainder/multiplication/hash helpers (zero compiler-rt libcalls)
/// - `sol_get_clock_sysvar` `timestamp` & `automated` interval guards
/// - Typed parameter range checks, signed/unsigned arithmetic overflow checks, and `Destroy` guards
pub fn emit_llvm_ir_from_mir(mir: &MirModule) -> String {
    emit_llvm_ir_with_options(mir, false)
}

/// Lowers a typed `MirModule` into SBPF v3-ready Solana LLVM IR where syscalls are emitted
/// as direct `murmur3_32` hash calls (`call ... inttoptr (i64 <hash> to ptr)(...)`) accepted
/// by Agave 4.4.2's strict SBPF v3 verifier without external symbol relocations.
pub fn emit_llvm_ir_sbf_v3_from_mir(mir: &MirModule) -> String {
    emit_llvm_ir_with_options(mir, true)
}

/// Lowers a typed `MirModule` into Solana SBF LLVM IR.
///
/// When `sbf_v3_syscalls` is `false`, syscall calls target external declarations
/// (`@sol_log_`, `@sol_set_return_data`, `@sol_get_clock_sysvar`, `@abort`) for native
/// host-harness linking and SBPF v0 symbol-relocated linking.
/// When `sbf_v3_syscalls` is `true`, syscall calls use direct `murmur3_32` hash addresses
/// for SBPF v3 (`llc -march=sbf -mcpu=v3`).
pub fn emit_llvm_ir_with_options(mir: &MirModule, sbf_v3_syscalls: bool) -> String {
    validate_solana_mir(mir).unwrap_or_else(|e| panic!("{e}"));
    let mod_info = ModuleTypeInfo::from_mir(mir);
    let mut out = String::new();
    out.push_str("; Generated by zorkc for Solana SBF (LLVM IR from MIR)\n");
    out.push_str(&format!("; Contract: {} (version {})\n", mir.name, mir.version));
    out.push_str("target triple = \"sbf-solana-solana\"\n\n");

    // Solana syscall declarations (symbol mode only) and LLVM i128 add/sub overflow intrinsics
    if !sbf_v3_syscalls {
        out.push_str("declare void @sol_log_(ptr, i64) nounwind\n");
        out.push_str("declare void @sol_set_return_data(ptr, i64) nounwind\n");
        out.push_str("declare i64 @sol_get_clock_sysvar(ptr) nounwind\n");
        out.push_str("declare i64 @sol_invoke_signed_c(ptr, ptr, i64, ptr, i64) nounwind\n");
        out.push_str("declare i64 @sol_create_program_address(ptr, i64, ptr, ptr) nounwind\n");
        out.push_str("declare i64 @sol_try_find_program_address(ptr, i64, ptr, ptr, ptr) nounwind\n");
        out.push_str("declare i64 @sol_sha256(ptr, i64, ptr) nounwind\n");
        out.push_str("declare void @abort() noreturn nounwind\n");
    }
    out.push_str("declare { i64, i1 } @llvm.uadd.with.overflow.i64(i64, i64) nounwind\n");
    out.push_str("declare { i128, i1 } @llvm.uadd.with.overflow.i128(i128, i128) nounwind\n");
    out.push_str("declare { i128, i1 } @llvm.usub.with.overflow.i128(i128, i128) nounwind\n");
    out.push_str("declare { i128, i1 } @llvm.sadd.with.overflow.i128(i128, i128) nounwind\n");
    out.push_str("declare { i128, i1 } @llvm.ssub.with.overflow.i128(i128, i128) nounwind\n\n");
    out.push_str("@.zork_spl_token_id = private unnamed_addr constant [32 x i8] c\"\\06\\DD\\F6\\E1\\D7\\65\\A1\\93\\D9\\CB\\E1\\46\\CE\\EB\\79\\AC\\1C\\B4\\85\\ED\\5F\\5B\\37\\91\\3A\\8C\\F5\\85\\7E\\FF\\00\\A9\", align 1\n");
    out.push_str("@.zork_system_id = private unnamed_addr constant [32 x i8] zeroinitializer, align 1\n");
    out.push_str("@.zork_hex_chars = private unnamed_addr constant [16 x i8] c\"0123456789abcdef\", align 1\n\n");
    let log_call = if sbf_v3_syscalls {
        format!("  call void inttoptr (i64 {SYSCALL_SOL_LOG} to ptr)(ptr %buf, i64 34)\n")
    } else {
        "  call void @sol_log_(ptr %buf, i64 34)\n".to_string()
    };
    out.push_str(&format!(
        "define internal void @zork_log_u128(i128 %val) nounwind {{\n\
entry:\n\
  %buf = alloca [34 x i8], align 1\n\
  %p0 = getelementptr inbounds [34 x i8], ptr %buf, i64 0, i64 0\n\
  store i8 48, ptr %p0, align 1\n\
  %p1 = getelementptr inbounds [34 x i8], ptr %buf, i64 0, i64 1\n\
  store i8 120, ptr %p1, align 1\n\
  %hi128 = lshr i128 %val, 64\n\
  %hi = trunc i128 %hi128 to i64\n\
  %lo = trunc i128 %val to i64\n\
  br label %loop\n\
loop:\n\
  %i = phi i64 [ 0, %entry ], [ %inext, %loop ]\n\
  %is_hi = icmp ult i64 %i, 16\n\
  %word = select i1 %is_hi, i64 %hi, i64 %lo\n\
  %mod_i = and i64 %i, 15\n\
  %rem = sub i64 15, %mod_i\n\
  %sh = mul i64 %rem, 4\n\
  %shifted = lshr i64 %word, %sh\n\
  %nib = and i64 %shifted, 15\n\
  %hptr = getelementptr inbounds [16 x i8], ptr @.zork_hex_chars, i64 0, i64 %nib\n\
  %hch = load i8, ptr %hptr, align 1\n\
  %dst_idx = add i64 %i, 2\n\
  %dptr = getelementptr inbounds [34 x i8], ptr %buf, i64 0, i64 %dst_idx\n\
  store i8 %hch, ptr %dptr, align 1\n\
  %inext = add i64 %i, 1\n\
  %cond = icmp ult i64 %inext, 32\n\
  br i1 %cond, label %loop, label %done\n\
done:\n\
{log_call}\
  ret void\n\
}}\n\n"
    ));

    // Self-contained Zork runtime helpers (zero compiler-rt libcalls)
    let runtime_helpers = r#"define internal i128 @zork_hash_combine(i128 %seed, i128 %val) nounwind {
entry:
  %lo0 = trunc i128 %seed to i64
  %hi_shift = lshr i128 %seed, 64
  %hi0 = trunc i128 %hi_shift to i64
  %vlo0 = trunc i128 %val to i64
  %vhi_shift = lshr i128 %val, 64
  %vhi0 = trunc i128 %vhi_shift to i64
  br label %loop_lo

loop_lo:
  %i0 = phi i64 [ 0, %entry ], [ %i0_next, %loop_lo ]
  %lo1 = phi i64 [ %lo0, %entry ], [ %lo1_mul, %loop_lo ]
  %hi1 = phi i64 [ %hi0, %entry ], [ %hi1_mul, %loop_lo ]
  %cur_vlo = phi i64 [ %vlo0, %entry ], [ %vlo_next, %loop_lo ]
  %b0 = and i64 %cur_vlo, 255
  %vlo_next = lshr i64 %cur_vlo, 8
  %lo1_xor = xor i64 %lo1, %b0
  %lo1_mul = mul i64 %lo1_xor, 1099511628211
  %b0_add = add i64 %b0, -7046029254386353131
  %hi1_xor = xor i64 %hi1, %b0_add
  %hi1_rl1 = shl i64 %hi1_xor, 13
  %hi1_rl2 = lshr i64 %hi1_xor, 51
  %hi1_rot = or i64 %hi1_rl1, %hi1_rl2
  %hi1_mul = mul i64 %hi1_rot, -4658895280553007687
  %i0_next = add i64 %i0, 1
  %cond0 = icmp ult i64 %i0_next, 8
  br i1 %cond0, label %loop_lo, label %loop_hi

loop_hi:
  %i1 = phi i64 [ 0, %loop_lo ], [ %i1_next, %loop_hi ]
  %lo2 = phi i64 [ %lo1_mul, %loop_lo ], [ %lo2_mul, %loop_hi ]
  %hi2 = phi i64 [ %hi1_mul, %loop_lo ], [ %hi2_mul, %loop_hi ]
  %cur_vhi = phi i64 [ %vhi0, %loop_lo ], [ %vhi_next, %loop_hi ]
  %b1 = and i64 %cur_vhi, 255
  %vhi_next = lshr i64 %cur_vhi, 8
  %lo2_xor = xor i64 %lo2, %b1
  %lo2_mul = mul i64 %lo2_xor, 1099511628211
  %b1_add = add i64 %b1, -7046029254386353131
  %hi2_xor = xor i64 %hi2, %b1_add
  %hi2_rl1 = shl i64 %hi2_xor, 13
  %hi2_rl2 = lshr i64 %hi2_xor, 51
  %hi2_rot = or i64 %hi2_rl1, %hi2_rl2
  %hi2_mul = mul i64 %hi2_rot, -4658895280553007687
  %i1_next = add i64 %i1, 1
  %cond1 = icmp ult i64 %i1_next, 8
  br i1 %cond1, label %loop_hi, label %done

done:
  %lo_rr1 = lshr i64 %lo2_mul, 17
  %lo_rr2 = shl i64 %lo2_mul, 47
  %lo_rr = or i64 %lo_rr1, %lo_rr2
  %hi_f1 = xor i64 %hi2_mul, %lo_rr
  %hi_f2 = mul i64 %hi_f1, -7723592293110705685
  %hi_ext = zext i64 %hi_f2 to i128
  %hi_up = shl i128 %hi_ext, 64
  %lo_ext = zext i64 %lo2_mul to i128
  %res0 = or i128 %hi_up, %lo_ext
  %res = or i128 %res0, 1
  ret i128 %res
}

define internal i128 @zork_hash_pubkey(ptr %key_ptr) nounwind {
entry:
  br label %loop

loop:
  %i = phi i64 [ 0, %entry ], [ %i_next, %loop ]
  %lo = phi i64 [ -3750763034362895579, %entry ], [ %lo_mul, %loop ]
  %hi = phi i64 [ -8925532866252464924, %entry ], [ %hi_mul, %loop ]
  %bptr = getelementptr i8, ptr %key_ptr, i64 %i
  %b8 = load i8, ptr %bptr, align 1
  %b = zext i8 %b8 to i64
  %lo_xor = xor i64 %lo, %b
  %lo_mul = mul i64 %lo_xor, 1099511628211
  %b_add = add i64 %b, -7046029254386353131
  %hi_xor = xor i64 %hi, %b_add
  %hi_rl1 = shl i64 %hi_xor, 13
  %hi_rl2 = lshr i64 %hi_xor, 51
  %hi_rot = or i64 %hi_rl1, %hi_rl2
  %hi_mul = mul i64 %hi_rot, -4658895280553007687
  %i_next = add i64 %i, 1
  %cond = icmp ult i64 %i_next, 32
  br i1 %cond, label %loop, label %done

done:
  %lo_rr1 = lshr i64 %lo_mul, 17
  %lo_rr2 = shl i64 %lo_mul, 47
  %lo_rr = or i64 %lo_rr1, %lo_rr2
  %hi_f1 = xor i64 %hi_mul, %lo_rr
  %hi_f2 = mul i64 %hi_f1, -7723592293110705685
  %hi_ext = zext i64 %hi_f2 to i128
  %hi_up = shl i128 %hi_ext, 64
  %lo_ext = zext i64 %lo_mul to i128
  %res0 = or i128 %hi_up, %lo_ext
  %res = or i128 %res0, 1
  ret i128 %res
}

define internal void @zork_copy_pubkey32(ptr %dst, ptr %src) nounwind {
entry:
  %lo = load i128, ptr %src, align 1
  %s_hi = getelementptr i8, ptr %src, i64 16
  %hi = load i128, ptr %s_hi, align 1
  store i128 %lo, ptr %dst, align 1
  %d_hi = getelementptr i8, ptr %dst, i64 16
  store i128 %hi, ptr %d_hi, align 1
  ret void
}

define internal void @zork_zero_pubkey32(ptr %dst) nounwind {
entry:
  store i128 0, ptr %dst, align 1
  %d_hi = getelementptr i8, ptr %dst, i64 16
  store i128 0, ptr %d_hi, align 1
  ret void
}

define internal i1 @zork_pubkey_is_zero(ptr %pk) nounwind {
entry:
  %lo = load i128, ptr %pk, align 1
  %p_hi = getelementptr i8, ptr %pk, i64 16
  %hi = load i128, ptr %p_hi, align 1
  %orv = or i128 %lo, %hi
  %z = icmp eq i128 %orv, 0
  ret i1 %z
}

define internal i1 @zork_is_signer_pubkey(ptr %signers, i64 %num_signers, ptr %expected) nounwind {
entry:
  br label %cond

cond:
  %i = phi i64 [ 0, %entry ], [ %i_next, %next ]
  %more = icmp ult i64 %i, %num_signers
  br i1 %more, label %body, label %not_found

body:
  %off = mul i64 %i, 32
  %sptr = getelementptr i8, ptr %signers, i64 %off
  %hit = call i1 @zork_pubkey_eq(ptr %sptr, ptr %expected)
  br i1 %hit, label %found, label %next

next:
  %i_next = add i64 %i, 1
  br label %cond

found:
  ret i1 1

not_found:
  ret i1 0
}

define internal i1 @zork_is_signer_u128_hash(ptr %signers, i64 %num_signers, i128 %expected) nounwind {
entry:
  br label %cond

cond:
  %i = phi i64 [ 0, %entry ], [ %i_next, %next ]
  %more = icmp ult i64 %i, %num_signers
  br i1 %more, label %body, label %not_found

body:
  %off = mul i64 %i, 32
  %sptr = getelementptr i8, ptr %signers, i64 %off
  %sh = call i128 @zork_hash_pubkey(ptr %sptr)
  %hit = icmp eq i128 %sh, %expected
  br i1 %hit, label %found, label %next

next:
  %i_next = add i64 %i, 1
  br label %cond

found:
  ret i1 1

not_found:
  ret i1 0
}

define internal i128 @zork_get_clock_timestamp() nounwind {
entry:
  %buf = alloca [40 x i8], align 8
  %p0 = getelementptr i64, ptr %buf, i64 0
  store i64 0, ptr %p0, align 8
  %p1 = getelementptr i64, ptr %buf, i64 1
  store i64 0, ptr %p1, align 8
  %p2 = getelementptr i64, ptr %buf, i64 2
  store i64 0, ptr %p2, align 8
  %p3 = getelementptr i64, ptr %buf, i64 3
  store i64 0, ptr %p3, align 8
  %p4 = getelementptr i64, ptr %buf, i64 4
  store i64 0, ptr %p4, align 8
  %rc = call i64 @sol_get_clock_sysvar(ptr %buf)
  %ok = icmp eq i64 %rc, 0
  br i1 %ok, label %read_ts, label %fail

fail:
  call void @abort()
  unreachable

read_ts:
  %ts_ptr = getelementptr i8, ptr %buf, i64 32
  %ts = load i64, ptr %ts_ptr, align 1
  %neg = icmp slt i64 %ts, 0
  br i1 %neg, label %clamp, label %pos

clamp:
  ret i128 0

pos:
  %ext = zext i64 %ts to i128
  ret i128 %ext
}

define internal { i128, i128 } @zork_udivrem_i128(i128 %lhs, i128 %rhs) nounwind {
entry:
  %is_zero = icmp eq i128 %rhs, 0
  br i1 %is_zero, label %div_zero, label %setup

div_zero:
  ret { i128, i128 } zeroinitializer

setup:
  %n_lo0 = trunc i128 %lhs to i64
  %n_sh = lshr i128 %lhs, 64
  %n_hi0 = trunc i128 %n_sh to i64
  %d_lo = trunc i128 %rhs to i64
  %d_sh = lshr i128 %rhs, 64
  %d_hi = trunc i128 %d_sh to i64
  br label %loop

loop:
  %i = phi i64 [ 0, %setup ], [ %i_next, %loop ]
  %q_hi = phi i64 [ 0, %setup ], [ %q_hi_next, %loop ]
  %q_lo = phi i64 [ 0, %setup ], [ %q_lo_next, %loop ]
  %r_hi = phi i64 [ 0, %setup ], [ %r_hi_next, %loop ]
  %r_lo = phi i64 [ 0, %setup ], [ %r_lo_next, %loop ]
  %n_hi = phi i64 [ %n_hi0, %setup ], [ %n_hi_next, %loop ]
  %n_lo = phi i64 [ %n_lo0, %setup ], [ %n_lo_next, %loop ]
  %n_hi_top = lshr i64 %n_hi, 63
  %n_lo_top = lshr i64 %n_lo, 63
  %r_lo_top = lshr i64 %r_lo, 63
  %r_hi_sh = shl i64 %r_hi, 1
  %r_hi_new = or i64 %r_hi_sh, %r_lo_top
  %r_lo_sh = shl i64 %r_lo, 1
  %r_lo_new = or i64 %r_lo_sh, %n_hi_top
  %n_hi_sh = shl i64 %n_hi, 1
  %n_hi_next = or i64 %n_hi_sh, %n_lo_top
  %n_lo_next = shl i64 %n_lo, 1
  %hi_gt = icmp ugt i64 %r_hi_new, %d_hi
  %hi_eq = icmp eq i64 %r_hi_new, %d_hi
  %lo_ge = icmp uge i64 %r_lo_new, %d_lo
  %eq_ge = and i1 %hi_eq, %lo_ge
  %ge = or i1 %hi_gt, %eq_ge
  %borrow = icmp ult i64 %r_lo_new, %d_lo
  %borrow64 = zext i1 %borrow to i64
  %r_lo_sub = sub i64 %r_lo_new, %d_lo
  %r_hi_sub0 = sub i64 %r_hi_new, %d_hi
  %r_hi_sub = sub i64 %r_hi_sub0, %borrow64
  %r_hi_next = select i1 %ge, i64 %r_hi_sub, i64 %r_hi_new
  %r_lo_next = select i1 %ge, i64 %r_lo_sub, i64 %r_lo_new
  %q_lo_top = lshr i64 %q_lo, 63
  %q_hi_sh = shl i64 %q_hi, 1
  %q_hi_next = or i64 %q_hi_sh, %q_lo_top
  %q_lo_sh = shl i64 %q_lo, 1
  %q_bit = zext i1 %ge to i64
  %q_lo_next = or i64 %q_lo_sh, %q_bit
  %i_next = add i64 %i, 1
  %more = icmp ult i64 %i_next, 128
  br i1 %more, label %loop, label %done

done:
  %q_hi128 = zext i64 %q_hi_next to i128
  %q_hi_up = shl i128 %q_hi128, 64
  %q_lo128 = zext i64 %q_lo_next to i128
  %q = or i128 %q_hi_up, %q_lo128
  %r_hi128 = zext i64 %r_hi_next to i128
  %r_hi_up = shl i128 %r_hi128, 64
  %r_lo128 = zext i64 %r_lo_next to i128
  %r = or i128 %r_hi_up, %r_lo128
  %p0 = insertvalue { i128, i128 } undef, i128 %q, 0
  %p1 = insertvalue { i128, i128 } %p0, i128 %r, 1
  ret { i128, i128 } %p1
}

define internal i128 @zork_udiv_i128(i128 %lhs, i128 %rhs) nounwind {
entry:
  %pair = call { i128, i128 } @zork_udivrem_i128(i128 %lhs, i128 %rhs)
  %q = extractvalue { i128, i128 } %pair, 0
  ret i128 %q
}

define internal i128 @zork_urem_i128(i128 %lhs, i128 %rhs) nounwind {
entry:
  %pair = call { i128, i128 } @zork_udivrem_i128(i128 %lhs, i128 %rhs)
  %r = extractvalue { i128, i128 } %pair, 1
  ret i128 %r
}

define internal i128 @zork_shl_i128(i128 %val, i128 %sh) nounwind {
entry:
  %oob = icmp uge i128 %sh, 128
  br i1 %oob, label %ret_zero, label %in_range

ret_zero:
  ret i128 0

in_range:
  %s = trunc i128 %sh to i64
  %is_zero = icmp eq i64 %s, 0
  br i1 %is_zero, label %ret_val, label %shift

ret_val:
  ret i128 %val

shift:
  %lo = trunc i128 %val to i64
  %hi128 = lshr i128 %val, 64
  %hi = trunc i128 %hi128 to i64
  %ge64 = icmp uge i64 %s, 64
  br i1 %ge64, label %hi_only, label %both

hi_only:
  %s2 = sub i64 %s, 64
  %h_only = shl i64 %lo, %s2
  %h_only_128 = zext i64 %h_only to i128
  %h_only_up = shl i128 %h_only_128, 64
  ret i128 %h_only_up

both:
  %inv = sub i64 64, %s
  %nlo = shl i64 %lo, %s
  %nhi_a = shl i64 %hi, %s
  %nhi_b = lshr i64 %lo, %inv
  %nhi = or i64 %nhi_a, %nhi_b
  %nhi_128 = zext i64 %nhi to i128
  %nhi_up = shl i128 %nhi_128, 64
  %nlo_128 = zext i64 %nlo to i128
  %res = or i128 %nhi_up, %nlo_128
  ret i128 %res
}

define internal i128 @zork_lshr_i128(i128 %val, i128 %sh) nounwind {
entry:
  %oob = icmp uge i128 %sh, 128
  br i1 %oob, label %ret_zero, label %in_range

ret_zero:
  ret i128 0

in_range:
  %s = trunc i128 %sh to i64
  %is_zero = icmp eq i64 %s, 0
  br i1 %is_zero, label %ret_val, label %shift

ret_val:
  ret i128 %val

shift:
  %lo = trunc i128 %val to i64
  %hi128 = lshr i128 %val, 64
  %hi = trunc i128 %hi128 to i64
  %ge64 = icmp uge i64 %s, 64
  br i1 %ge64, label %lo_only, label %both

lo_only:
  %s2 = sub i64 %s, 64
  %l_only = lshr i64 %hi, %s2
  %l_only_128 = zext i64 %l_only to i128
  ret i128 %l_only_128

both:
  %inv = sub i64 64, %s
  %nhi = lshr i64 %hi, %s
  %nlo_a = lshr i64 %lo, %s
  %nlo_b = shl i64 %hi, %inv
  %nlo = or i64 %nlo_a, %nlo_b
  %nhi_128 = zext i64 %nhi to i128
  %nhi_up = shl i128 %nhi_128, 64
  %nlo_128 = zext i64 %nlo to i128
  %res = or i128 %nhi_up, %nlo_128
  ret i128 %res
}

define internal { i128, i1 } @zork_umul_ov_i128(i128 %lhs, i128 %rhs) nounwind {
entry:
  %a_lo = trunc i128 %lhs to i64
  %a_sh = lshr i128 %lhs, 64
  %a_hi = trunc i128 %a_sh to i64
  %b_lo = trunc i128 %rhs to i64
  %b_sh = lshr i128 %rhs, 64
  %b_hi = trunc i128 %b_sh to i64
  %a0 = and i64 %a_lo, 4294967295
  %a1 = lshr i64 %a_lo, 32
  %a2 = and i64 %a_hi, 4294967295
  %a3 = lshr i64 %a_hi, 32
  %b0 = and i64 %b_lo, 4294967295
  %b1 = lshr i64 %b_lo, 32
  %b2 = and i64 %b_hi, 4294967295
  %b3 = lshr i64 %b_hi, 32

  %p00 = mul i64 %a0, %b0
  %p01 = mul i64 %a0, %b1
  %p10 = mul i64 %a1, %b0
  %p02 = mul i64 %a0, %b2
  %p11 = mul i64 %a1, %b1
  %p20 = mul i64 %a2, %b0
  %p03 = mul i64 %a0, %b3
  %p12 = mul i64 %a1, %b2
  %p21 = mul i64 %a2, %b1
  %p30 = mul i64 %a3, %b0

  %limb0 = and i64 %p00, 4294967295
  %c1 = lshr i64 %p00, 32

  %p01_lo = and i64 %p01, 4294967295
  %p01_hi = lshr i64 %p01, 32
  %p10_lo = and i64 %p10, 4294967295
  %p10_hi = lshr i64 %p10, 32
  %s1_0 = add i64 %c1, %p01_lo
  %s1 = add i64 %s1_0, %p10_lo
  %limb1 = and i64 %s1, 4294967295
  %c2_0 = lshr i64 %s1, 32
  %c2_1 = add i64 %c2_0, %p01_hi
  %c2 = add i64 %c2_1, %p10_hi

  %p02_lo = and i64 %p02, 4294967295
  %p02_hi = lshr i64 %p02, 32
  %p11_lo = and i64 %p11, 4294967295
  %p11_hi = lshr i64 %p11, 32
  %p20_lo = and i64 %p20, 4294967295
  %p20_hi = lshr i64 %p20, 32
  %s2_0 = add i64 %c2, %p02_lo
  %s2_1 = add i64 %s2_0, %p11_lo
  %s2 = add i64 %s2_1, %p20_lo
  %limb2 = and i64 %s2, 4294967295
  %c3_0 = lshr i64 %s2, 32
  %c3_1 = add i64 %c3_0, %p02_hi
  %c3_2 = add i64 %c3_1, %p11_hi
  %c3 = add i64 %c3_2, %p20_hi

  %p03_lo = and i64 %p03, 4294967295
  %p03_hi = lshr i64 %p03, 32
  %p12_lo = and i64 %p12, 4294967295
  %p12_hi = lshr i64 %p12, 32
  %p21_lo = and i64 %p21, 4294967295
  %p21_hi = lshr i64 %p21, 32
  %p30_lo = and i64 %p30, 4294967295
  %p30_hi = lshr i64 %p30, 32
  %s3_0 = add i64 %c3, %p03_lo
  %s3_1 = add i64 %s3_0, %p12_lo
  %s3_2 = add i64 %s3_1, %p21_lo
  %s3 = add i64 %s3_2, %p30_lo
  %limb3 = and i64 %s3, 4294967295
  %c4_0 = lshr i64 %s3, 32
  %c4_1 = add i64 %c4_0, %p03_hi
  %c4_2 = add i64 %c4_1, %p12_hi
  %c4_3 = add i64 %c4_2, %p21_hi
  %c4 = add i64 %c4_3, %p30_hi

  %ov_c4 = icmp ne i64 %c4, 0
  %a1_nz = icmp ne i64 %a1, 0
  %b3_nz = icmp ne i64 %b3, 0
  %ov_13 = and i1 %a1_nz, %b3_nz
  %a2_nz = icmp ne i64 %a2, 0
  %b23_or = or i64 %b2, %b3
  %b23_nz = icmp ne i64 %b23_or, 0
  %ov_2x = and i1 %a2_nz, %b23_nz
  %a3_nz = icmp ne i64 %a3, 0
  %b123_or0 = or i64 %b1, %b2
  %b123_or = or i64 %b123_or0, %b3
  %b123_nz = icmp ne i64 %b123_or, 0
  %ov_3x = and i1 %a3_nz, %b123_nz
  %ov_0 = or i1 %ov_c4, %ov_13
  %ov_1 = or i1 %ov_2x, %ov_3x
  %ov = or i1 %ov_0, %ov_1

  %limb1_up = shl i64 %limb1, 32
  %res_lo = or i64 %limb0, %limb1_up
  %limb3_up = shl i64 %limb3, 32
  %res_hi = or i64 %limb2, %limb3_up
  %res_hi128 = zext i64 %res_hi to i128
  %res_hi_up = shl i128 %res_hi128, 64
  %res_lo128 = zext i64 %res_lo to i128
  %res = or i128 %res_hi_up, %res_lo128
  %out0 = insertvalue { i128, i1 } undef, i128 %res, 0
  %out1 = insertvalue { i128, i1 } %out0, i1 %ov, 1
  ret { i128, i1 } %out1
}

define internal i128 @zork_sdiv_i128(i128 %lhs, i128 %rhs) nounwind {
entry:
  %neg_a = icmp slt i128 %lhs, 0
  %neg_b = icmp slt i128 %rhs, 0
  %neg = xor i1 %neg_a, %neg_b
  %a_neg = sub i128 0, %lhs
  %abs_a = select i1 %neg_a, i128 %a_neg, i128 %lhs
  %b_neg = sub i128 0, %rhs
  %abs_b = select i1 %neg_b, i128 %b_neg, i128 %rhs
  %q = call i128 @zork_udiv_i128(i128 %abs_a, i128 %abs_b)
  %q_neg = sub i128 0, %q
  %res = select i1 %neg, i128 %q_neg, i128 %q
  ret i128 %res
}

define internal i128 @zork_srem_i128(i128 %lhs, i128 %rhs) nounwind {
entry:
  %neg_a = icmp slt i128 %lhs, 0
  %neg_b = icmp slt i128 %rhs, 0
  %a_neg = sub i128 0, %lhs
  %abs_a = select i1 %neg_a, i128 %a_neg, i128 %lhs
  %b_neg = sub i128 0, %rhs
  %abs_b = select i1 %neg_b, i128 %b_neg, i128 %rhs
  %r = call i128 @zork_urem_i128(i128 %abs_a, i128 %abs_b)
  %r_neg = sub i128 0, %r
  %res = select i1 %neg_a, i128 %r_neg, i128 %r
  ret i128 %res
}

define internal { i128, i1 } @zork_smul_ov_i128(i128 %lhs, i128 %rhs) nounwind {
entry:
  %a_zero = icmp eq i128 %lhs, 0
  %b_zero = icmp eq i128 %rhs, 0
  %any_zero = or i1 %a_zero, %b_zero
  br i1 %any_zero, label %ret_zero, label %calc

ret_zero:
  ret { i128, i1 } zeroinitializer

calc:
  %neg_a = icmp slt i128 %lhs, 0
  %neg_b = icmp slt i128 %rhs, 0
  %neg = xor i1 %neg_a, %neg_b
  %a_neg = sub i128 0, %lhs
  %abs_a = select i1 %neg_a, i128 %a_neg, i128 %lhs
  %b_neg = sub i128 0, %rhs
  %abs_b = select i1 %neg_b, i128 %b_neg, i128 %rhs
  %upair = call { i128, i1 } @zork_umul_ov_i128(i128 %abs_a, i128 %abs_b)
  %mag = extractvalue { i128, i1 } %upair, 0
  %uov = extractvalue { i128, i1 } %upair, 1
  %ov_pos = icmp ugt i128 %mag, 170141183460469231731687303715884105727
  %ov_neg = icmp ugt i128 %mag, 170141183460469231731687303715884105728
  %mag_ov = select i1 %neg, i1 %ov_neg, i1 %ov_pos
  %ov = or i1 %uov, %mag_ov
  %neg_mag = sub i128 0, %mag
  %res = select i1 %neg, i128 %neg_mag, i128 %mag
  %out0 = insertvalue { i128, i1 } undef, i128 %res, 0
  %out1 = insertvalue { i128, i1 } %out0, i1 %ov, 1
  ret { i128, i1 } %out1
}

define internal i128 @zork_kv_get(ptr %data, i64 %data_len, i128 %key) nounwind {
entry:
  %slots = udiv i64 %data_len, 32
  %empty = icmp eq i64 %slots, 0
  br i1 %empty, label %full_abort, label %init

init:
  %k = or i128 %key, 1
  %k_lo = trunc i128 %k to i64
  %start = urem i64 %k_lo, %slots
  br label %loop

loop:
  %step = phi i64 [ 0, %init ], [ %step_next, %next ]
  %sum = add i64 %start, %step
  %idx = urem i64 %sum, %slots
  %off = mul i64 %idx, 32
  %kptr = getelementptr i8, ptr %data, i64 %off
  %sk = load i128, ptr %kptr, align 1
  %hit = icmp eq i128 %sk, %k
  br i1 %hit, label %found, label %check_zero

found:
  %voff = add i64 %off, 16
  %vptr = getelementptr i8, ptr %data, i64 %voff
  %val = load i128, ptr %vptr, align 1
  ret i128 %val

check_zero:
  %is_zero = icmp eq i128 %sk, 0
  br i1 %is_zero, label %not_found, label %next

next:
  %step_next = add i64 %step, 1
  %more = icmp ult i64 %step_next, %slots
  br i1 %more, label %loop, label %full_abort

not_found:
  ret i128 0

full_abort:
  call void @abort()
  unreachable
}

define internal i64 @zork_kv_set(ptr %data, i64 %data_len, i128 %key, i128 %val) nounwind {
entry:
  %slots = udiv i64 %data_len, 32
  %empty = icmp eq i64 %slots, 0
  br i1 %empty, label %full, label %init

init:
  %k = or i128 %key, 1
  %k_lo = trunc i128 %k to i64
  %start = urem i64 %k_lo, %slots
  br label %loop

loop:
  %step = phi i64 [ 0, %init ], [ %step_next, %next ]
  %sum = add i64 %start, %step
  %idx = urem i64 %sum, %slots
  %off = mul i64 %idx, 32
  %kptr = getelementptr i8, ptr %data, i64 %off
  %sk = load i128, ptr %kptr, align 1
  %hit = icmp eq i128 %sk, %k
  %is_zero = icmp eq i128 %sk, 0
  %slot_ok = or i1 %hit, %is_zero
  br i1 %slot_ok, label %store, label %next

store:
  store i128 %k, ptr %kptr, align 1
  %voff = add i64 %off, 16
  %vptr = getelementptr i8, ptr %data, i64 %voff
  store i128 %val, ptr %vptr, align 1
  ret i64 0

next:
  %step_next = add i64 %step, 1
  %more = icmp ult i64 %step_next, %slots
  br i1 %more, label %loop, label %full

full:
  ret i64 4
}

define internal i1 @zork_pubkey_eq(ptr %a, ptr %b) nounwind {
entry:
  br label %loop

loop:
  %i = phi i64 [ 0, %entry ], [ %i_next, %next ]
  %more = icmp ult i64 %i, 32
  br i1 %more, label %cmp, label %eq

cmp:
  %ap = getelementptr i8, ptr %a, i64 %i
  %bp = getelementptr i8, ptr %b, i64 %i
  %ab = load i8, ptr %ap, align 1
  %bb = load i8, ptr %bp, align 1
  %hit = icmp eq i8 %ab, %bb
  br i1 %hit, label %next, label %neq

next:
  %i_next = add i64 %i, 1
  br label %loop

eq:
  ret i1 1

neq:
  ret i1 0
}

define internal void @zork_kv_get_pubkey(ptr %data, i64 %data_len, i128 %key, ptr %out32) nounwind {
entry:
  %lo = call i128 @zork_kv_get(ptr %data, i64 %data_len, i128 %key)
  %hi_key = call i128 @zork_hash_combine(i128 %key, i128 __PUBKEY_HI_TAG__)
  %hi = call i128 @zork_kv_get(ptr %data, i64 %data_len, i128 %hi_key)
  store i128 %lo, ptr %out32, align 1
  %p_hi = getelementptr i8, ptr %out32, i64 16
  store i128 %hi, ptr %p_hi, align 1
  ret void
}

define internal i64 @zork_kv_set_pubkey(ptr %data, i64 %data_len, i128 %key, ptr %pk32) nounwind {
entry:
  %lo = load i128, ptr %pk32, align 1
  %rc1 = call i64 @zork_kv_set(ptr %data, i64 %data_len, i128 %key, i128 %lo)
  %ok1 = icmp eq i64 %rc1, 0
  br i1 %ok1, label %set_hi, label %fail1

fail1:
  ret i64 %rc1

set_hi:
  %p_hi = getelementptr i8, ptr %pk32, i64 16
  %hi = load i128, ptr %p_hi, align 1
  %hi_key = call i128 @zork_hash_combine(i128 %key, i128 __PUBKEY_HI_TAG__)
  %rc2 = call i64 @zork_kv_set(ptr %data, i64 %data_len, i128 %hi_key, i128 %hi)
  ret i64 %rc2
}

define internal i128 @zork_kv_get_pubkey_hash(ptr %data, i64 %data_len, i128 %key) nounwind {
entry:
  %pk = alloca [32 x i8], align 1
  call void @zork_kv_get_pubkey(ptr %data, i64 %data_len, i128 %key, ptr %pk)
  %h = call i128 @zork_hash_pubkey(ptr %pk)
  ret i128 %h
}

define internal void @zork_copy_bytes(ptr %dst, ptr %src, i64 %len) nounwind {
entry:
  br label %loop
loop:
  %i = phi i64 [ 0, %entry ], [ %next, %body ]
  %cond = icmp ult i64 %i, %len
  br i1 %cond, label %body, label %done
body:
  %sp = getelementptr i8, ptr %src, i64 %i
  %dp = getelementptr i8, ptr %dst, i64 %i
  %b = load i8, ptr %sp, align 1
  store i8 %b, ptr %dp, align 1
  %next = add i64 %i, 1
  br label %loop
done:
  ret void
}

define internal i1 @zork_bytes_eq(ptr %a, i64 %a_len, ptr %b, i64 %b_len) nounwind {
entry:
  %same_len = icmp eq i64 %a_len, %b_len
  br i1 %same_len, label %loop, label %no
loop:
  %i = phi i64 [ 0, %entry ], [ %next, %cmp_step ]
  %cond = icmp ult i64 %i, %a_len
  br i1 %cond, label %body, label %yes
body:
  %ap = getelementptr i8, ptr %a, i64 %i
  %bp = getelementptr i8, ptr %b, i64 %i
  %ab = load i8, ptr %ap, align 1
  %bb = load i8, ptr %bp, align 1
  %eq = icmp eq i8 %ab, %bb
  br i1 %eq, label %cmp_step, label %no
cmp_step:
  %next = add i64 %i, 1
  br label %loop
yes:
  ret i1 1
no:
  ret i1 0
}

define internal i64 @zork_read_arg_bytes(ptr %ix_data, i64 %ix_len, ptr %off_ptr, ptr %out_buf, ptr %out_len_ptr) nounwind {
entry:
  %off = load i64, ptr %off_ptr, align 1
  %p1 = call { i64, i1 } @llvm.uadd.with.overflow.i64(i64 %off, i64 4)
  %after_len = extractvalue { i64, i1 } %p1, 0
  %ov1 = extractvalue { i64, i1 } %p1, 1
  %oob1 = icmp ugt i64 %after_len, %ix_len
  %bad1 = or i1 %ov1, %oob1
  br i1 %bad1, label %err, label %read_len
read_len:
  %lptr = getelementptr i8, ptr %ix_data, i64 %off
  %len32 = load i32, ptr %lptr, align 1
  %len = zext i32 %len32 to i64
  %too_big = icmp ugt i64 %len, __MAX_BYTES_LEN__
  br i1 %too_big, label %err, label %check_end
check_end:
  %p2 = call { i64, i1 } @llvm.uadd.with.overflow.i64(i64 %after_len, i64 %len)
  %end = extractvalue { i64, i1 } %p2, 0
  %ov2 = extractvalue { i64, i1 } %p2, 1
  %oob2 = icmp ugt i64 %end, %ix_len
  %bad2 = or i1 %ov2, %oob2
  br i1 %bad2, label %err, label %copy
copy:
  %src = getelementptr i8, ptr %ix_data, i64 %after_len
  call void @zork_copy_bytes(ptr %out_buf, ptr %src, i64 %len)
  store i64 %end, ptr %off_ptr, align 1
  store i64 %len, ptr %out_len_ptr, align 1
  ret i64 0
err:
  ret i64 9
}

define internal i64 @zork_kv_set_bytes(ptr %data, i64 %data_len, i128 %key, ptr %src, i64 %len) nounwind {
entry:
  %chunk = alloca i128, align 1
  %too_big = icmp ugt i64 %len, __MAX_BYTES_LEN__
  br i1 %too_big, label %err9, label %start
err9:
  ret i64 9
start:
  %old_raw = call i128 @zork_kv_get(ptr %data, i64 %data_len, i128 %key)
  %old_gt = icmp ugt i128 %old_raw, __MAX_BYTES_LEN__
  %old_trunc = trunc i128 %old_raw to i64
  %old_len = select i1 %old_gt, i64 __MAX_BYTES_LEN__, i64 %old_trunc
  %old_p15 = add i64 %old_len, 15
  %old_chunks = udiv i64 %old_p15, 16
  %new_p15 = add i64 %len, 15
  %new_chunks = udiv i64 %new_p15, 16
  %len128 = zext i64 %len to i128
  %rc_len = call i64 @zork_kv_set(ptr %data, i64 %data_len, i128 %key, i128 %len128)
  %ok_len = icmp eq i64 %rc_len, 0
  br i1 %ok_len, label %prep_base, label %fail_len
fail_len:
  ret i64 %rc_len
prep_base:
  %base_ck = call i128 @zork_hash_combine(i128 %key, i128 __BYTES_CHUNK_TAG__)
  br label %wloop
wloop:
  %ci = phi i64 [ 0, %prep_base ], [ %ci_next, %wstep ]
  %wcond = icmp ult i64 %ci, %new_chunks
  br i1 %wcond, label %wbody, label %cloop
wbody:
  store i128 0, ptr %chunk, align 1
  %cstart = mul i64 %ci, 16
  %crem = sub i64 %len, %cstart
  %rem_lt = icmp ult i64 %crem, 16
  %take = select i1 %rem_lt, i64 %crem, i64 16
  %csrc = getelementptr i8, ptr %src, i64 %cstart
  call void @zork_copy_bytes(ptr %chunk, ptr %csrc, i64 %take)
  %cval = load i128, ptr %chunk, align 1
  %ci128 = zext i64 %ci to i128
  %ck = call i128 @zork_hash_combine(i128 %base_ck, i128 %ci128)
  %rc_w = call i64 @zork_kv_set(ptr %data, i64 %data_len, i128 %ck, i128 %cval)
  %ok_w = icmp eq i64 %rc_w, 0
  br i1 %ok_w, label %wstep, label %fail_w
fail_w:
  ret i64 %rc_w
wstep:
  %ci_next = add i64 %ci, 1
  br label %wloop
cloop:
  %zi = phi i64 [ %ci, %wloop ], [ %zi_next, %zstep ]
  %zcond = icmp ult i64 %zi, %old_chunks
  br i1 %zcond, label %zbody, label %done
zbody:
  %zi128 = zext i64 %zi to i128
  %zck = call i128 @zork_hash_combine(i128 %base_ck, i128 %zi128)
  %rc_z = call i64 @zork_kv_set(ptr %data, i64 %data_len, i128 %zck, i128 0)
  %ok_z = icmp eq i64 %rc_z, 0
  br i1 %ok_z, label %zstep, label %fail_z
fail_z:
  ret i64 %rc_z
zstep:
  %zi_next = add i64 %zi, 1
  br label %cloop
done:
  ret i64 0
}

define internal i64 @zork_kv_get_bytes(ptr %data, i64 %data_len, i128 %key, ptr %out, i64 %max_len) nounwind {
entry:
  %chunk = alloca i128, align 1
  %len_raw = call i128 @zork_kv_get(ptr %data, i64 %data_len, i128 %key)
  %max128 = zext i64 %max_len to i128
  %len_gt = icmp ugt i128 %len_raw, %max128
  %len_trunc = trunc i128 %len_raw to i64
  %len = select i1 %len_gt, i64 %max_len, i64 %len_trunc
  %len_p15 = add i64 %len, 15
  %nchunks = udiv i64 %len_p15, 16
  %base_ck = call i128 @zork_hash_combine(i128 %key, i128 __BYTES_CHUNK_TAG__)
  br label %rloop
rloop:
  %ci = phi i64 [ 0, %entry ], [ %ci_next, %rbody ]
  %rcond = icmp ult i64 %ci, %nchunks
  br i1 %rcond, label %rbody, label %done
rbody:
  %ci128 = zext i64 %ci to i128
  %ck = call i128 @zork_hash_combine(i128 %base_ck, i128 %ci128)
  %cval = call i128 @zork_kv_get(ptr %data, i64 %data_len, i128 %ck)
  store i128 %cval, ptr %chunk, align 1
  %cstart = mul i64 %ci, 16
  %crem = sub i64 %len, %cstart
  %rem_lt = icmp ult i64 %crem, 16
  %take = select i1 %rem_lt, i64 %crem, i64 16
  %cdst = getelementptr i8, ptr %out, i64 %cstart
  call void @zork_copy_bytes(ptr %cdst, ptr %chunk, i64 %take)
  %ci_next = add i64 %ci, 1
  br label %rloop
done:
  ret i64 %len
}

define internal i64 @zork_require_owner(ptr %acct_infos, i64 %num_accounts, i64 %acct_idx, i64 %prog_idx) nounwind {
entry:
  %a_ok = icmp ult i64 %acct_idx, %num_accounts
  %p_ok = icmp ult i64 %prog_idx, %num_accounts
  %ok = and i1 %a_ok, %p_ok
  br i1 %ok, label %check, label %bad_acct

bad_acct:
  ret i64 1

check:
  %a_off = mul i64 %acct_idx, 56
  %a_ptr = getelementptr i8, ptr %acct_infos, i64 %a_off
  %a_own_p = getelementptr i8, ptr %a_ptr, i64 32
  %a_own = load ptr, ptr %a_own_p, align 8
  %p_off = mul i64 %prog_idx, 56
  %p_ptr = getelementptr i8, ptr %acct_infos, i64 %p_off
  %p_key = load ptr, ptr %p_ptr, align 8
  %eq = call i1 @zork_pubkey_eq(ptr %a_own, ptr %p_key)
  br i1 %eq, label %pass, label %bad_owner

bad_owner:
  ret i64 8

pass:
  ret i64 0
}

define internal i64 @zork_cpi_invoke_zork(ptr %acct_infos, i64 %num_accounts, ptr %caller_prog_id, ptr %ix_buf, i64 %ix_len) nounwind {
entry:
  %metas = alloca [32 x i8], align 8
  %ix = alloca [40 x i8], align 8
  %enough = icmp sge i64 %num_accounts, 3
  br i1 %enough, label %check_exec, label %no_callee

no_callee:
  ret i64 1

check_exec:
  %pinfo_ex = getelementptr i8, ptr %acct_infos, i64 106
  %p_exec = load i8, ptr %pinfo_ex, align 1
  %is_exec = icmp ne i8 %p_exec, 0
  br i1 %is_exec, label %verify_own, label %not_exec

not_exec:
  ret i64 8

verify_own:
  %own_rc = call i64 @zork_require_owner(ptr %acct_infos, i64 %num_accounts, i64 2, i64 1)
  %own_ok = icmp eq i64 %own_rc, 0
  br i1 %own_ok, label %build_cpi, label %ret_own_err

ret_own_err:
  ret i64 %own_rc

build_cpi:
  %prog_info = getelementptr i8, ptr %acct_infos, i64 56
  %prog_key = load ptr, ptr %prog_info, align 8
  %state_info = getelementptr i8, ptr %acct_infos, i64 112
  %state_key = load ptr, ptr %state_info, align 8
  ; meta[0] = target state (writable=1, signer=0)
  store ptr %state_key, ptr %metas, align 8
  %m0_w = getelementptr i8, ptr %metas, i64 8
  store i8 1, ptr %m0_w, align 1
  %m0_s = getelementptr i8, ptr %metas, i64 9
  store i8 0, ptr %m0_s, align 1
  %has_a3 = icmp sge i64 %num_accounts, 4
  br i1 %has_a3, label %add_a3, label %one_meta

add_a3:
  %a3_info = getelementptr i8, ptr %acct_infos, i64 168
  %a3_key = load ptr, ptr %a3_info, align 8
  %a3_sig_p = getelementptr i8, ptr %a3_info, i64 48
  %a3_sig = load i8, ptr %a3_sig_p, align 1
  %a3_wrt_p = getelementptr i8, ptr %a3_info, i64 49
  %a3_wrt = load i8, ptr %a3_wrt_p, align 1
  %m1 = getelementptr i8, ptr %metas, i64 16
  store ptr %a3_key, ptr %m1, align 8
  %m1_w = getelementptr i8, ptr %m1, i64 8
  store i8 %a3_wrt, ptr %m1_w, align 1
  %m1_s = getelementptr i8, ptr %m1, i64 9
  store i8 %a3_sig, ptr %m1_s, align 1
  br label %do_invoke

one_meta:
  br label %do_invoke

do_invoke:
  %n_metas = phi i64 [ 2, %add_a3 ], [ 1, %one_meta ]
  store ptr %prog_key, ptr %ix, align 8
  %ix_accts = getelementptr i8, ptr %ix, i64 8
  store ptr %metas, ptr %ix_accts, align 8
  %ix_alen = getelementptr i8, ptr %ix, i64 16
  store i64 %n_metas, ptr %ix_alen, align 8
  %ix_data_p = getelementptr i8, ptr %ix, i64 24
  store ptr %ix_buf, ptr %ix_data_p, align 8
  %ix_dlen_p = getelementptr i8, ptr %ix, i64 32
  store i64 %ix_len, ptr %ix_dlen_p, align 8
  %cpi_rc = call i64 @sol_invoke_signed_c(ptr %ix, ptr %acct_infos, i64 %num_accounts, ptr null, i64 0)
  ret i64 %cpi_rc
}

define internal i64 @zork_system_create_account(ptr %acct_infos, i64 %num_accounts, i64 %lamports, i64 %space, ptr %owner_prog_id, ptr %program_id) nounwind {
entry:
  %metas = alloca [32 x i8], align 8
  %data = alloca [52 x i8], align 1
  %ix = alloca [40 x i8], align 8
  %enough = icmp sge i64 %num_accounts, 3
  br i1 %enough, label %build, label %err_accts

err_accts:
  ret i64 1

build:
  %payer_info = getelementptr i8, ptr %acct_infos, i64 56
  %payer_key = load ptr, ptr %payer_info, align 8
  %new_info = getelementptr i8, ptr %acct_infos, i64 112
  %new_key = load ptr, ptr %new_info, align 8
  %new_sig_p = getelementptr i8, ptr %new_info, i64 48
  %new_sig = load i8, ptr %new_sig_p, align 1
  store ptr %payer_key, ptr %metas, align 8
  %m0w = getelementptr i8, ptr %metas, i64 8
  store i8 1, ptr %m0w, align 1
  %m0s = getelementptr i8, ptr %metas, i64 9
  store i8 1, ptr %m0s, align 1
  %m1 = getelementptr i8, ptr %metas, i64 16
  store ptr %new_key, ptr %m1, align 8
  %m1w = getelementptr i8, ptr %m1, i64 8
  store i8 1, ptr %m1w, align 1
  %m1s = getelementptr i8, ptr %m1, i64 9
  store i8 1, ptr %m1s, align 1
  store i32 0, ptr %data, align 1
  %p_lam = getelementptr i8, ptr %data, i64 4
  store i64 %lamports, ptr %p_lam, align 1
  %p_sp = getelementptr i8, ptr %data, i64 12
  store i64 %space, ptr %p_sp, align 1
  br label %copy_own

copy_own:
  %oi = phi i64 [ 0, %build ], [ %oi_next, %copy_own ]
  %sp_o = getelementptr i8, ptr %owner_prog_id, i64 %oi
  %sb_o = load i8, ptr %sp_o, align 1
  %do_off = add i64 %oi, 20
  %dp_o = getelementptr i8, ptr %data, i64 %do_off
  store i8 %sb_o, ptr %dp_o, align 1
  %oi_next = add i64 %oi, 1
  %omore = icmp ult i64 %oi_next, 32
  br i1 %omore, label %copy_own, label %invoke

invoke:
  store ptr @.zork_system_id, ptr %ix, align 8
  %ix_accts = getelementptr i8, ptr %ix, i64 8
  store ptr %metas, ptr %ix_accts, align 8
  %ix_alen = getelementptr i8, ptr %ix, i64 16
  store i64 2, ptr %ix_alen, align 8
  %ix_data_p = getelementptr i8, ptr %ix, i64 24
  store ptr %data, ptr %ix_data_p, align 8
  %ix_dlen_p = getelementptr i8, ptr %ix, i64 32
  store i64 52, ptr %ix_dlen_p, align 8
  %new_is_sig = icmp ne i8 %new_sig, 0
  br i1 %new_is_sig, label %invoke_plain, label %invoke_pda

invoke_plain:
  %rc = call i64 @sol_invoke_signed_c(ptr %ix, ptr %acct_infos, i64 %num_accounts, ptr null, i64 0)
  ret i64 %rc

invoke_pda:
  %rc_pda = call i64 @zork_spl_invoke_if_pda(ptr %ix, ptr %acct_infos, i64 %num_accounts, ptr %new_key, ptr %program_id)
  ret i64 %rc_pda
}

define internal i64 @zork_spl_initialize_mint(ptr %acct_infos, i64 %num_accounts, i8 %decimals, ptr %mint_auth) nounwind {
entry:
  %metas = alloca [32 x i8], align 8
  %data = alloca [67 x i8], align 1
  %ix = alloca [40 x i8], align 8
  %enough = icmp sge i64 %num_accounts, 3
  br i1 %enough, label %build, label %err_accts

err_accts:
  ret i64 1

build:
  %mint_info = getelementptr i8, ptr %acct_infos, i64 56
  %mint_key = load ptr, ptr %mint_info, align 8
  %mint_wrt_p = getelementptr i8, ptr %mint_info, i64 49
  %mint_wrt = load i8, ptr %mint_wrt_p, align 1
  %mint_wrt_ok = icmp ne i8 %mint_wrt, 0
  br i1 %mint_wrt_ok, label %mint_check_owner, label %mint_err_ro

mint_err_ro:
  ret i64 7

mint_check_owner:
  %mint_own_p = getelementptr i8, ptr %mint_info, i64 32
  %mint_own = load ptr, ptr %mint_own_p, align 8
  %mint_own_ok = call i1 @zork_pubkey_eq(ptr %mint_own, ptr @.zork_spl_token_id)
  br i1 %mint_own_ok, label %mint_build_ix, label %mint_err_owner

mint_err_owner:
  ret i64 8

mint_build_ix:
  %rent_info = getelementptr i8, ptr %acct_infos, i64 112
  %rent_key = load ptr, ptr %rent_info, align 8
  store ptr %mint_key, ptr %metas, align 8
  %m0w = getelementptr i8, ptr %metas, i64 8
  store i8 1, ptr %m0w, align 1
  %m0s = getelementptr i8, ptr %metas, i64 9
  store i8 0, ptr %m0s, align 1
  %m1 = getelementptr i8, ptr %metas, i64 16
  store ptr %rent_key, ptr %m1, align 8
  %m1w = getelementptr i8, ptr %m1, i64 8
  store i8 0, ptr %m1w, align 1
  %m1s = getelementptr i8, ptr %m1, i64 9
  store i8 0, ptr %m1s, align 1
  store i8 0, ptr %data, align 1
  %p_dec = getelementptr i8, ptr %data, i64 1
  store i8 %decimals, ptr %p_dec, align 1
  br label %copy_auth

copy_auth:
  %ai = phi i64 [ 0, %mint_build_ix ], [ %ai_next, %copy_auth ]
  %sp_a = getelementptr i8, ptr %mint_auth, i64 %ai
  %sb_a = load i8, ptr %sp_a, align 1
  %da_off = add i64 %ai, 2
  %dp_a = getelementptr i8, ptr %data, i64 %da_off
  store i8 %sb_a, ptr %dp_a, align 1
  %ai_next = add i64 %ai, 1
  %amore = icmp ult i64 %ai_next, 32
  br i1 %amore, label %copy_auth, label %zero_freeze

zero_freeze:
  %p_opt = getelementptr i8, ptr %data, i64 34
  store i8 0, ptr %p_opt, align 1
  store ptr @.zork_spl_token_id, ptr %ix, align 8
  %ix_accts = getelementptr i8, ptr %ix, i64 8
  store ptr %metas, ptr %ix_accts, align 8
  %ix_alen = getelementptr i8, ptr %ix, i64 16
  store i64 2, ptr %ix_alen, align 8
  %ix_data_p = getelementptr i8, ptr %ix, i64 24
  store ptr %data, ptr %ix_data_p, align 8
  %ix_dlen_p = getelementptr i8, ptr %ix, i64 32
  store i64 67, ptr %ix_dlen_p, align 8
  %rc = call i64 @sol_invoke_signed_c(ptr %ix, ptr %acct_infos, i64 %num_accounts, ptr null, i64 0)
  ret i64 %rc
}

define internal i64 @zork_spl_op_9(ptr %acct_infos, i64 %num_accounts, i8 %op, i64 %amount, ptr %program_id) nounwind {
entry:
  %metas = alloca [48 x i8], align 8
  %data = alloca [9 x i8], align 1
  %ix = alloca [40 x i8], align 8
  %enough = icmp sge i64 %num_accounts, 4
  br i1 %enough, label %build, label %err_accts

err_accts:
  ret i64 1

build:
  %a1_info = getelementptr i8, ptr %acct_infos, i64 56
  %a1_key = load ptr, ptr %a1_info, align 8
  %a1_wrt_p = getelementptr i8, ptr %a1_info, i64 49
  %a1_wrt = load i8, ptr %a1_wrt_p, align 1
  %a2_info = getelementptr i8, ptr %acct_infos, i64 112
  %a2_key = load ptr, ptr %a2_info, align 8
  %a2_wrt_p = getelementptr i8, ptr %a2_info, i64 49
  %a2_wrt = load i8, ptr %a2_wrt_p, align 1
  %a1_wrt_ok = icmp ne i8 %a1_wrt, 0
  %a2_wrt_ok = icmp ne i8 %a2_wrt, 0
  %both_wrt = and i1 %a1_wrt_ok, %a2_wrt_ok
  br i1 %both_wrt, label %op9_check_owner, label %op9_err_ro

op9_err_ro:
  ret i64 7

op9_check_owner:
  %a1_own_p = getelementptr i8, ptr %a1_info, i64 32
  %a1_own = load ptr, ptr %a1_own_p, align 8
  %a1_own_ok = call i1 @zork_pubkey_eq(ptr %a1_own, ptr @.zork_spl_token_id)
  %a2_own_p = getelementptr i8, ptr %a2_info, i64 32
  %a2_own = load ptr, ptr %a2_own_p, align 8
  %a2_own_ok = call i1 @zork_pubkey_eq(ptr %a2_own, ptr @.zork_spl_token_id)
  %both_own = and i1 %a1_own_ok, %a2_own_ok
  br i1 %both_own, label %op9_build_ix, label %op9_err_owner

op9_err_owner:
  ret i64 8

op9_build_ix:
  %a3_info = getelementptr i8, ptr %acct_infos, i64 168
  %a3_key = load ptr, ptr %a3_info, align 8
  %a3_sig_p = getelementptr i8, ptr %a3_info, i64 48
  %a3_sig = load i8, ptr %a3_sig_p, align 1
  store ptr %a1_key, ptr %metas, align 8
  %m0w = getelementptr i8, ptr %metas, i64 8
  store i8 1, ptr %m0w, align 1
  %m0s = getelementptr i8, ptr %metas, i64 9
  store i8 0, ptr %m0s, align 1
  %m1 = getelementptr i8, ptr %metas, i64 16
  store ptr %a2_key, ptr %m1, align 8
  %m1w = getelementptr i8, ptr %m1, i64 8
  store i8 1, ptr %m1w, align 1
  %m1s = getelementptr i8, ptr %m1, i64 9
  store i8 0, ptr %m1s, align 1
  %m2 = getelementptr i8, ptr %metas, i64 32
  store ptr %a3_key, ptr %m2, align 8
  %m2w = getelementptr i8, ptr %m2, i64 8
  store i8 0, ptr %m2w, align 1
  %m2s = getelementptr i8, ptr %m2, i64 9
  store i8 1, ptr %m2s, align 1
  store i8 %op, ptr %data, align 1
  %p_amt = getelementptr i8, ptr %data, i64 1
  store i64 %amount, ptr %p_amt, align 1
  store ptr @.zork_spl_token_id, ptr %ix, align 8
  %ix_accts = getelementptr i8, ptr %ix, i64 8
  store ptr %metas, ptr %ix_accts, align 8
  %ix_alen = getelementptr i8, ptr %ix, i64 16
  store i64 3, ptr %ix_alen, align 8
  %ix_data_p = getelementptr i8, ptr %ix, i64 24
  store ptr %data, ptr %ix_data_p, align 8
  %ix_dlen_p = getelementptr i8, ptr %ix, i64 32
  store i64 9, ptr %ix_dlen_p, align 8
  %a3_is_sig = icmp ne i8 %a3_sig, 0
  br i1 %a3_is_sig, label %invoke_plain, label %invoke_pda

invoke_plain:
  %rc_p = call i64 @sol_invoke_signed_c(ptr %ix, ptr %acct_infos, i64 %num_accounts, ptr null, i64 0)
  ret i64 %rc_p

invoke_pda:
  %rc_s = call i64 @zork_spl_invoke_if_pda(ptr %ix, ptr %acct_infos, i64 %num_accounts, ptr %a3_key, ptr %program_id)
  ret i64 %rc_s
}

define internal i64 @zork_spl_mint_to(ptr %acct_infos, i64 %num_accounts, i64 %amount, ptr %program_id) nounwind {
entry:
  %rc = call i64 @zork_spl_op_9(ptr %acct_infos, i64 %num_accounts, i8 7, i64 %amount, ptr %program_id)
  ret i64 %rc
}

define internal i64 @zork_spl_transfer(ptr %acct_infos, i64 %num_accounts, i64 %amount, ptr %program_id) nounwind {
entry:
  %rc = call i64 @zork_spl_op_9(ptr %acct_infos, i64 %num_accounts, i8 3, i64 %amount, ptr %program_id)
  ret i64 %rc
}

define internal i64 @zork_spl_burn(ptr %acct_infos, i64 %num_accounts, i64 %amount, ptr %program_id) nounwind {
entry:
  %rc = call i64 @zork_spl_op_9(ptr %acct_infos, i64 %num_accounts, i8 8, i64 %amount, ptr %program_id)
  ret i64 %rc
}

"#;
    let pubkey_hi_tag_str = PUBKEY_HI_TAG.to_string();
    let bytes_chunk_tag_str = BYTES_CHUNK_TAG.to_string();
    let max_bytes_len_str = MAX_BYTES_LEN.to_string();
    let helpers_tagged = runtime_helpers
        .replace("__PUBKEY_HI_TAG__", &pubkey_hi_tag_str)
        .replace("__BYTES_CHUNK_TAG__", &bytes_chunk_tag_str)
        .replace("__MAX_BYTES_LEN__", &max_bytes_len_str);
    if sbf_v3_syscalls {
        let v3_helpers = helpers_tagged
            .replace(
                "call i64 @sol_get_clock_sysvar(ptr %buf)",
                &format!("call i64 inttoptr (i64 {SYSCALL_SOL_GET_CLOCK_SYSVAR} to ptr)(ptr %buf)"),
            )
            .replace(
                "call void @abort()",
                &format!("call void inttoptr (i64 {SYSCALL_ABORT} to ptr)()"),
            )
            .replace(
                "call i64 @sol_invoke_signed_c(",
                &format!("call i64 inttoptr (i64 {SYSCALL_SOL_INVOKE_SIGNED_C} to ptr)("),
            );
        out.push_str(&v3_helpers);
    } else {
        out.push_str(&helpers_tagged);
    }

    // Emit global string constants for emitted events
    let mut event_globals: BTreeMap<String, (String, usize)> = BTreeMap::new();
    let collect_events = |f: &MirFunction, map: &mut BTreeMap<String, (String, usize)>| {
        for bb in &f.blocks {
            for stmt in &bb.stmts {
                if let MirStmt::Emit { event_name, .. } = stmt {
                    if !map.contains_key(event_name) {
                        let id = map.len();
                        let sym = format!("@.ev_{id}");
                        let len = event_name.len();
                        map.insert(event_name.clone(), (sym, len));
                    }
                }
            }
        }
    };
    if let Some(init) = &mir.init {
        collect_events(init, &mut event_globals);
    }
    for func in &mir.functions {
        collect_events(func, &mut event_globals);
    }
    for (name, (sym, len)) in &event_globals {
        out.push_str(&format!("{sym} = private unnamed_addr constant [{len} x i8] c\"{name}\", align 1\n"));
    }
    if !event_globals.is_empty() {
        out.push('\n');
    }

    // Emit global byte constants for String/Bytes literals
    let mut error_globals: BTreeMap<String, (String, usize)> = BTreeMap::new();
    for (idx, err) in mir.errors.iter().enumerate() {
        let sym = format!("@.err_{idx}");
        let len = err.name.len();
        error_globals.insert(err.name.clone(), (sym.clone(), len));
        out.push_str(&format!(
            "{sym} = private unnamed_addr constant [{len} x i8] c\"{}\", align 1\n",
            err.name
        ));
    }
    if !error_globals.is_empty() {
        out.push('\n');
    }

    let mut str_globals: BTreeMap<String, (String, usize)> = BTreeMap::new();
    if let Some(init) = &mir.init {
        collect_str_lits_from_func(init, &mut str_globals);
    }
    for func in &mir.functions {
        collect_str_lits_from_func(func, &mut str_globals);
    }
    for (lit, (sym, len)) in &str_globals {
        let esc: String = lit.as_bytes().iter().map(|b| format!("\\{b:02X}")).collect();
        out.push_str(&format!(
            "{sym} = private unnamed_addr constant [{len} x i8] c\"{esc}\", align 1\n"
        ));
    }
    if !str_globals.is_empty() {
        out.push('\n');
    }

    // Emit global constants for all literal PDA seeds and @zork_verify_pda / @zork_spl_invoke_if_pda helpers
    let all_lit_pdas = all_literal_pda_seeds(mir);
    let mut all_lit_globals: BTreeMap<String, Vec<(String, usize)>> = BTreeMap::new();
    let mut pda_seed_globals: Vec<(String, usize)> = Vec::new();
    for (ei, (rec_name, seeds)) in all_lit_pdas.iter().enumerate() {
        let mut syms = Vec::new();
        for (si, sb) in seeds.iter().enumerate() {
            let sym = if ei == 0 {
                format!("@.pda_seed_{si}")
            } else {
                format!("@.pda_{ei}_seed_{si}")
            };
            let esc: String = sb.iter().map(|b| format!("\\{b:02X}")).collect();
            out.push_str(&format!(
                "{sym} = private unnamed_addr constant [{} x i8] c\"{esc}\", align 1\n",
                sb.len()
            ));
            syms.push((sym, sb.len()));
        }
        if ei == 0 {
            pda_seed_globals = syms.clone();
        }
        all_lit_globals.insert(rec_name.clone(), syms);
    }
    if !pda_seed_globals.is_empty() {
        out.push_str("define internal i64 @zork_verify_pda(ptr %acct0_key, ptr %program_id) nounwind {\nentry:\n");
        let n_seeds = pda_seed_globals.len();
        out.push_str(&format!("  %seeds = alloca [{} x i8], align 8\n", n_seeds * 16));
        for (i, (sym, len)) in pda_seed_globals.iter().enumerate() {
            let off_a = i * 16;
            let off_l = i * 16 + 8;
            out.push_str(&format!("  %sa_{i} = getelementptr i8, ptr %seeds, i64 {off_a}\n"));
            out.push_str(&format!("  store ptr {sym}, ptr %sa_{i}, align 8\n"));
            out.push_str(&format!("  %sl_{i} = getelementptr i8, ptr %seeds, i64 {off_l}\n"));
            out.push_str(&format!("  store i64 {len}, ptr %sl_{i}, align 8\n"));
        }
        out.push_str("  %derived = alloca [32 x i8], align 1\n");
        out.push_str("  %bump = alloca i8, align 1\n");
        if sbf_v3_syscalls {
            out.push_str(&format!(
                "  %rc = call i64 inttoptr (i64 {SYSCALL_SOL_TRY_FIND_PROGRAM_ADDRESS} to ptr)(ptr %seeds, i64 {n_seeds}, ptr %program_id, ptr %derived, ptr %bump)\n"
            ));
        } else {
            out.push_str(&format!(
                "  %rc = call i64 @sol_try_find_program_address(ptr %seeds, i64 {n_seeds}, ptr %program_id, ptr %derived, ptr %bump)\n"
            ));
        }
        out.push_str("  %rc_ok = icmp eq i64 %rc, 0\n");
        out.push_str("  br i1 %rc_ok, label %cmp_pda, label %bad_pda\n");
        out.push_str("cmp_pda:\n");
        out.push_str("  %eq = call i1 @zork_pubkey_eq(ptr %acct0_key, ptr %derived)\n");
        out.push_str("  br i1 %eq, label %ok_pda, label %bad_pda\n");
        out.push_str("ok_pda:\n  ret i64 0\n");
        out.push_str("bad_pda:\n  ret i64 19\n");
        out.push_str("}\n\n");

        // Multi-PDA signed SPL CPI helper (checks every literal PDA entity in mir.record_seeds)
        out.push_str("define internal i64 @zork_spl_invoke_if_pda(ptr %ix, ptr %acct_infos, i64 %num_accounts, ptr %signer_key, ptr %program_id) nounwind {\nentry:\n");
        out.push_str("  %group = alloca [16 x i8], align 8\n");
        out.push_str("  %derived = alloca [32 x i8], align 1\n");
        out.push_str("  %bump = alloca i8, align 1\n");
        let n_pdas = all_lit_pdas.len();
        // Hoist all seed array allocas into entry: so SBF llc never rejects dynamic stack allocs.
        for (ei, (rec_name, _)) in all_lit_pdas.iter().enumerate() {
            let n_seeds = all_lit_globals[rec_name].len();
            let n_sign = n_seeds + 1;
            out.push_str(&format!("  %fseeds_{ei} = alloca [{} x i8], align 8\n", n_seeds * 16));
            out.push_str(&format!("  %sseeds_{ei} = alloca [{} x i8], align 8\n", n_sign * 16));
        }
        for (ei, (rec_name, _)) in all_lit_pdas.iter().enumerate() {
            let syms = &all_lit_globals[rec_name];
            let n_seeds = syms.len();
            let n_sign = n_seeds + 1;
            let next_lbl = if ei + 1 < n_pdas {
                format!("try_pda_{}", ei + 1)
            } else {
                "plain".to_string()
            };
            if ei > 0 {
                out.push_str(&format!("try_pda_{ei}:\n"));
            }
            for (si, (sym, len)) in syms.iter().enumerate() {
                let off_a = si * 16;
                let off_l = si * 16 + 8;
                out.push_str(&format!("  %fa_{ei}_{si} = getelementptr i8, ptr %fseeds_{ei}, i64 {off_a}\n"));
                out.push_str(&format!("  store ptr {sym}, ptr %fa_{ei}_{si}, align 8\n"));
                out.push_str(&format!("  %fl_{ei}_{si} = getelementptr i8, ptr %fseeds_{ei}, i64 {off_l}\n"));
                out.push_str(&format!("  store i64 {len}, ptr %fl_{ei}_{si}, align 8\n"));
                out.push_str(&format!("  %sa_{ei}_{si} = getelementptr i8, ptr %sseeds_{ei}, i64 {off_a}\n"));
                out.push_str(&format!("  store ptr {sym}, ptr %sa_{ei}_{si}, align 8\n"));
                out.push_str(&format!("  %sl_{ei}_{si} = getelementptr i8, ptr %sseeds_{ei}, i64 {off_l}\n"));
                out.push_str(&format!("  store i64 {len}, ptr %sl_{ei}_{si}, align 8\n"));
            }
            let bump_off_a = n_seeds * 16;
            let bump_off_l = n_seeds * 16 + 8;
            out.push_str(&format!("  %ba_{ei} = getelementptr i8, ptr %sseeds_{ei}, i64 {bump_off_a}\n"));
            out.push_str(&format!("  store ptr %bump, ptr %ba_{ei}, align 8\n"));
            out.push_str(&format!("  %bl_{ei} = getelementptr i8, ptr %sseeds_{ei}, i64 {bump_off_l}\n"));
            out.push_str(&format!("  store i64 1, ptr %bl_{ei}, align 8\n"));
            if sbf_v3_syscalls {
                out.push_str(&format!(
                    "  %frc_{ei} = call i64 inttoptr (i64 {SYSCALL_SOL_TRY_FIND_PROGRAM_ADDRESS} to ptr)(ptr %fseeds_{ei}, i64 {n_seeds}, ptr %program_id, ptr %derived, ptr %bump)\n"
                ));
            } else {
                out.push_str(&format!(
                    "  %frc_{ei} = call i64 @sol_try_find_program_address(ptr %fseeds_{ei}, i64 {n_seeds}, ptr %program_id, ptr %derived, ptr %bump)\n"
                ));
            }
            out.push_str(&format!("  %fok_{ei} = icmp eq i64 %frc_{ei}, 0\n"));
            out.push_str(&format!("  br i1 %fok_{ei}, label %chk_key_{ei}, label %{next_lbl}\n"));
            out.push_str(&format!("chk_key_{ei}:\n"));
            out.push_str(&format!("  %eq_{ei} = call i1 @zork_pubkey_eq(ptr %signer_key, ptr %derived)\n"));
            out.push_str(&format!("  br i1 %eq_{ei}, label %signed_{ei}, label %{next_lbl}\n"));
            out.push_str(&format!("signed_{ei}:\n"));
            out.push_str(&format!("  store ptr %sseeds_{ei}, ptr %group, align 8\n"));
            out.push_str(&format!("  %gl_{ei} = getelementptr i8, ptr %group, i64 8\n"));
            out.push_str(&format!("  store i64 {n_sign}, ptr %gl_{ei}, align 8\n"));
            if sbf_v3_syscalls {
                out.push_str(&format!(
                    "  %rcs_{ei} = call i64 inttoptr (i64 {SYSCALL_SOL_INVOKE_SIGNED_C} to ptr)(ptr %ix, ptr %acct_infos, i64 %num_accounts, ptr %group, i64 1)\n"
                ));
            } else {
                out.push_str(&format!(
                    "  %rcs_{ei} = call i64 @sol_invoke_signed_c(ptr %ix, ptr %acct_infos, i64 %num_accounts, ptr %group, i64 1)\n"
                ));
            }
            out.push_str(&format!("  ret i64 %rcs_{ei}\n"));
        }
        out.push_str("plain:\n");
        if sbf_v3_syscalls {
            out.push_str(&format!(
                "  %rcp = call i64 inttoptr (i64 {SYSCALL_SOL_INVOKE_SIGNED_C} to ptr)(ptr %ix, ptr %acct_infos, i64 %num_accounts, ptr null, i64 0)\n"
            ));
        } else {
            out.push_str("  %rcp = call i64 @sol_invoke_signed_c(ptr %ix, ptr %acct_infos, i64 %num_accounts, ptr null, i64 0)\n");
        }
        out.push_str("  ret i64 %rcp\n");
        out.push_str("}\n\n");
    } else {
        out.push_str("define internal i64 @zork_spl_invoke_if_pda(ptr %ix, ptr %acct_infos, i64 %num_accounts, ptr %signer_key, ptr %program_id) nounwind {\nentry:\n");
        if sbf_v3_syscalls {
            out.push_str(&format!(
                "  %rc = call i64 inttoptr (i64 {SYSCALL_SOL_INVOKE_SIGNED_C} to ptr)(ptr %ix, ptr %acct_infos, i64 %num_accounts, ptr null, i64 0)\n"
            ));
        } else {
            out.push_str("  %rc = call i64 @sol_invoke_signed_c(ptr %ix, ptr %acct_infos, i64 %num_accounts, ptr null, i64 0)\n");
        }
        out.push_str("  ret i64 %rc\n}\n\n");
    }

    let has_init = mir.init.is_some();
    if let Some(init) = &mir.init {
        let disc = mir.functions.len();
        let sym = format!("zork_{}_init", mir.name.to_lowercase());
        out.push_str(&format!("; init (entity field defaults, discriminant={disc})\n"));
        out.push_str(&format!(
            "define i64 @{sym}(ptr %accounts, i64 %num_accounts, ptr %data, i64 %data_len, ptr %ix_data, i64 %ix_len, i128 %caller, ptr %caller_pk, i1 %has_signer, ptr %signers, i64 %num_signers, ptr %program_id, ptr %acct_infos) nounwind {{\nentry:\n"
        ));
        let mut ctx = LlvmLowerCtx::new(init, &mod_info, true, sbf_v3_syscalls);
        ctx.event_globals = event_globals.clone();
        ctx.error_globals = error_globals.clone();
        ctx.str_globals = str_globals.clone();
        ctx.pda_seed_globals = pda_seed_globals.clone();
        ctx.prepare_slots(&mut out, init);
        let init_pda_checks = resolve_func_pda_checks(mir, init);
        let init_pda_pre = emit_llvm_pda_allocas(&mut out, &mut ctx, &init_pda_checks, &all_lit_globals);
        ctx.decode_params(&mut out, init, "init");
        emit_llvm_pda_checks(&mut out, &mut ctx, &init_pda_checks, &init_pda_pre, &all_lit_globals, sbf_v3_syscalls);

        // Require signer, check not already initialized, set OWNER_KEY = caller
        out.push_str("  br i1 %has_signer, label %init_chk, label %init_no_signer\n");
        out.push_str("init_no_signer:\n  ret i64 13\n");
        out.push_str("init_chk:\n");
        let init_cur = ctx.fresh("init_cur");
        let init_fresh = ctx.fresh("init_fresh");
        out.push_str(&format!(
            "  {init_cur} = call i128 @zork_kv_get(ptr %data, i64 %data_len, i128 {INIT_KEY})\n"
        ));
        out.push_str(&format!("  {init_fresh} = icmp eq i128 {init_cur}, 0\n"));
        out.push_str(&format!("  br i1 {init_fresh}, label %init_set_owner, label %init_already\n"));
        out.push_str("init_already:\n  ret i64 5\n");
        out.push_str("init_set_owner:\n");
        let own_rc = ctx.fresh("own_rc");
        out.push_str(&format!(
            "  {own_rc} = call i64 @zork_kv_set_pubkey(ptr %data, i64 %data_len, i128 {OWNER_KEY}, ptr %caller_pk)\n"
        ));
        ctx.check_rc(&mut out, &own_rc);

        for (name, pty, _) in &init.params {
            if let MirType::Record(rec) = pty {
                if mod_info.destroyed_records.contains(rec) {
                    if let Some(slot) = ctx.local_slots.get(name).cloned() {
                        let dbase = const_hash_key_128(&format!("__destroyed.{rec}"));
                        let id_v = ctx.fresh("rec_id");
                        let dk = ctx.fresh("rec_dk");
                        let dv = ctx.fresh("rec_dv");
                        let dok = ctx.fresh("rec_dok");
                        let ok_l = format!("rec_ok_{}", ctx.tmp_counter);
                        let fail_l = format!("rec_dest_{}", ctx.tmp_counter);
                        ctx.tmp_counter += 1;
                        out.push_str(&format!("  {id_v} = load i128, ptr {slot}, align 1\n"));
                        out.push_str(&format!("  {dk} = call i128 @zork_hash_combine(i128 {dbase}, i128 {id_v})\n"));
                        out.push_str(&format!("  {dv} = call i128 @zork_kv_get(ptr %data, i64 %data_len, i128 {dk})\n"));
                        out.push_str(&format!("  {dok} = icmp eq i128 {dv}, 0\n"));
                        out.push_str(&format!("  br i1 {dok}, label %{ok_l}, label %{fail_l}\n"));
                        out.push_str(&format!("{fail_l}:\n  ret i64 12\n"));
                        out.push_str(&format!("{ok_l}:\n"));
                    }
                }
            }
        }

        ctx.lower_blocks(&mut out, &init.blocks);
        out.push_str("}\n\n");
    }

    for (idx, func) in mir.functions.iter().enumerate() {
        let sym = format!("zork_{}_{}", mir.name.to_lowercase(), func.name);
        out.push_str(&format!("; action {} (discriminant={})\n", func.name, idx));
        out.push_str(&format!(
            "define i64 @{sym}(ptr %accounts, i64 %num_accounts, ptr %data, i64 %data_len, ptr %ix_data, i64 %ix_len, i128 %caller, ptr %caller_pk, i1 %has_signer, ptr %signers, i64 %num_signers, ptr %program_id, ptr %acct_infos) nounwind {{\n"
        ));
        out.push_str("entry:\n");
        let owner_pk_alloca = if matches!(&func.auth_check, Some(MirValue::Owner)) {
            let s = "%auth_owner_pk".to_string();
            out.push_str(&format!("  {s} = alloca [32 x i8], align 1\n"));
            Some(s)
        } else {
            None
        };

        let mut ctx = LlvmLowerCtx::new(func, &mod_info, false, sbf_v3_syscalls);
        ctx.event_globals = event_globals.clone();
        ctx.error_globals = error_globals.clone();
        ctx.str_globals = str_globals.clone();
        ctx.pda_seed_globals = pda_seed_globals.clone();
        ctx.prepare_slots(&mut out, func);
        let fn_pda_checks = resolve_func_pda_checks(mir, func);
        let fn_pda_pre = emit_llvm_pda_allocas(&mut out, &mut ctx, &fn_pda_checks, &all_lit_globals);
        ctx.decode_params(&mut out, func, &idx.to_string());
        emit_llvm_pda_checks(&mut out, &mut ctx, &fn_pda_checks, &fn_pda_pre, &all_lit_globals, sbf_v3_syscalls);

        // Verify contract initialized when mir.init.is_some()
        if has_init {
            let init_v = ctx.fresh("is_init");
            let init_ok = ctx.fresh("init_ok");
            out.push_str(&format!(
                "  {init_v} = call i128 @zork_kv_get(ptr %data, i64 %data_len, i128 {INIT_KEY})\n"
            ));
            out.push_str(&format!("  {init_ok} = icmp ne i128 {init_v}, 0\n"));
            out.push_str(&format!("  br i1 {init_ok}, label %auth_{idx}, label %err_uninit_{idx}\n"));
            out.push_str(&format!("err_uninit_{idx}:\n  ret i64 18\n"));
            out.push_str(&format!("auth_{idx}:\n"));
        }

        // Auth / signer check
        if let Some(auth) = &func.auth_check {
            match auth {
                MirValue::Bool(true) => {}
                MirValue::Caller => {
                    out.push_str(&format!("  br i1 %has_signer, label %body_{idx}, label %err_auth_{idx}\n"));
                    out.push_str(&format!("err_auth_{idx}:\n  ret i64 13\n"));
                    out.push_str(&format!("body_{idx}:\n"));
                }
                MirValue::Owner => {
                    let opk = owner_pk_alloca.as_deref().unwrap_or("%auth_owner_pk");
                    let cp_ok = ctx.fresh("auth_cp_ok");
                    let both_ok = ctx.fresh("auth_both_ok");
                    let eq = ctx.fresh("auth_eq");
                    let cmp_lbl = format!("auth_own_cmp_{idx}");
                    out.push_str(&format!("  {cp_ok} = icmp ne ptr %caller_pk, null\n"));
                    out.push_str(&format!("  {both_ok} = and i1 %has_signer, {cp_ok}\n"));
                    out.push_str(&format!("  br i1 {both_ok}, label %{cmp_lbl}, label %err_auth_{idx}\n"));
                    out.push_str(&format!("{cmp_lbl}:\n"));
                    out.push_str(&format!(
                        "  call void @zork_kv_get_pubkey(ptr %data, i64 %data_len, i128 {OWNER_KEY}, ptr {opk})\n"
                    ));
                    out.push_str(&format!(
                        "  {eq} = call i1 @zork_pubkey_eq(ptr %caller_pk, ptr {opk})\n"
                    ));
                    out.push_str(&format!("  br i1 {eq}, label %body_{idx}, label %err_auth_{idx}\n"));
                    out.push_str(&format!("err_auth_{idx}:\n  ret i64 13\n"));
                    out.push_str(&format!("body_{idx}:\n"));
                }
                other => {
                    if let Some(auth_slot) = ctx.pk_auth_slot.clone() {
                        if let Some(exp_ptr) = ctx.lower_pubkey_ptr(&mut out, other, &auth_slot) {
                            let cp_ok = ctx.fresh("auth_cp_ok");
                            let hs_cp = ctx.fresh("auth_hs_cp");
                            let cmp_lbl = format!("auth_expr_cmp_{idx}");
                            let eq_caller = ctx.fresh("auth_eq_c");
                            let in_signers = ctx.fresh("auth_in_s");
                            let any_match = ctx.fresh("auth_match");
                            out.push_str(&format!("  {cp_ok} = icmp ne ptr %caller_pk, null\n"));
                            out.push_str(&format!("  {hs_cp} = and i1 %has_signer, {cp_ok}\n"));
                            out.push_str(&format!("  br i1 {hs_cp}, label %{cmp_lbl}, label %err_auth_{idx}\n"));
                            out.push_str(&format!("{cmp_lbl}:\n"));
                            out.push_str(&format!("  {eq_caller} = call i1 @zork_pubkey_eq(ptr %caller_pk, ptr {exp_ptr})\n"));
                            out.push_str(&format!(
                                "  {in_signers} = call i1 @zork_is_signer_pubkey(ptr %signers, i64 %num_signers, ptr {exp_ptr})\n"
                            ));
                            out.push_str(&format!("  {any_match} = or i1 {eq_caller}, {in_signers}\n"));
                            out.push_str(&format!("  br i1 {any_match}, label %body_{idx}, label %err_auth_{idx}\n"));
                            out.push_str(&format!("err_auth_{idx}:\n  ret i64 13\n"));
                            out.push_str(&format!("body_{idx}:\n"));
                        } else {
                            let expected = ctx.lower_val(&mut out, other);
                            let eq_caller = ctx.fresh("auth_eq_c");
                            let in_signers = ctx.fresh("auth_in_s");
                            let any_match = ctx.fresh("auth_match");
                            let ok = ctx.fresh("auth_ok");
                            out.push_str(&format!("  {eq_caller} = icmp eq i128 %caller, {expected}\n"));
                            out.push_str(&format!(
                                "  {in_signers} = call i1 @zork_is_signer_u128_hash(ptr %signers, i64 %num_signers, i128 {expected})\n"
                            ));
                            out.push_str(&format!("  {any_match} = or i1 {eq_caller}, {in_signers}\n"));
                            out.push_str(&format!("  {ok} = and i1 %has_signer, {any_match}\n"));
                            out.push_str(&format!("  br i1 {ok}, label %body_{idx}, label %err_auth_{idx}\n"));
                            out.push_str(&format!("err_auth_{idx}:\n  ret i64 13\n"));
                            out.push_str(&format!("body_{idx}:\n"));
                        }
                    } else {
                        let expected = ctx.lower_val(&mut out, other);
                        let eq_caller = ctx.fresh("auth_eq_c");
                        let in_signers = ctx.fresh("auth_in_s");
                        let any_match = ctx.fresh("auth_match");
                        let ok = ctx.fresh("auth_ok");
                        out.push_str(&format!("  {eq_caller} = icmp eq i128 %caller, {expected}\n"));
                        out.push_str(&format!(
                            "  {in_signers} = call i1 @zork_is_signer_u128_hash(ptr %signers, i64 %num_signers, i128 {expected})\n"
                        ));
                        out.push_str(&format!("  {any_match} = or i1 {eq_caller}, {in_signers}\n"));
                        out.push_str(&format!("  {ok} = and i1 %has_signer, {any_match}\n"));
                        out.push_str(&format!("  br i1 {ok}, label %body_{idx}, label %err_auth_{idx}\n"));
                        out.push_str(&format!("err_auth_{idx}:\n  ret i64 13\n"));
                        out.push_str(&format!("body_{idx}:\n"));
                    }
                }
            }
        }

        // Reject destroyed record instances if any Destroy exists for that record type
        for (name, pty, _) in &func.params {
            if let MirType::Record(rec) = pty {
                if mod_info.destroyed_records.contains(rec) {
                    if let Some(slot) = ctx.local_slots.get(name).cloned() {
                        let dbase = const_hash_key_128(&format!("__destroyed.{rec}"));
                        let id_v = ctx.fresh("rec_id");
                        let dk = ctx.fresh("rec_dk");
                        let dv = ctx.fresh("rec_dv");
                        let dok = ctx.fresh("rec_dok");
                        let ok_l = format!("rec_ok_{}", ctx.tmp_counter);
                        let fail_l = format!("rec_dest_{}", ctx.tmp_counter);
                        ctx.tmp_counter += 1;
                        out.push_str(&format!("  {id_v} = load i128, ptr {slot}, align 1\n"));
                        out.push_str(&format!("  {dk} = call i128 @zork_hash_combine(i128 {dbase}, i128 {id_v})\n"));
                        out.push_str(&format!("  {dv} = call i128 @zork_kv_get(ptr %data, i64 %data_len, i128 {dk})\n"));
                        out.push_str(&format!("  {dok} = icmp eq i128 {dv}, 0\n"));
                        out.push_str(&format!("  br i1 {dok}, label %{ok_l}, label %{fail_l}\n"));
                        out.push_str(&format!("{fail_l}:\n  ret i64 12\n"));
                        out.push_str(&format!("{ok_l}:\n"));
                    }
                }
            }
        }

        // Automated keeper Clock sysvar interval guard
        if func.automated {
            let lr_base = const_hash_key_128(&format!("fn.{}.last_run", func.name));
            let now_reg = ctx.fresh("auto_now");
            out.push_str(&format!("  {now_reg} = call i128 @zork_get_clock_timestamp()\n"));
            let lr_key = match &func.automated_interval {
                Some(MirValue::Field { base, .. }) if ctx.record_types.contains_key(base) && ctx.local_slots.contains_key(base) => {
                    let id_reg = ctx.lower_val(&mut out, &MirValue::Local(base.clone()));
                    let kreg = ctx.fresh("lr_key");
                    out.push_str(&format!(
                        "  {kreg} = call i128 @zork_hash_combine(i128 {lr_base}, i128 {id_reg})\n"
                    ));
                    kreg
                }
                _ => format!("{lr_base}"),
            };
            let lr_cur = ctx.fresh("last_run");
            let due = ctx.fresh("auto_due");
            out.push_str(&format!(
                "  {lr_cur} = call i128 @zork_kv_get(ptr %data, i64 %data_len, i128 {lr_key})\n"
            ));
            out.push_str(&format!("  {due} = icmp uge i128 {now_reg}, {lr_cur}\n"));
            out.push_str(&format!("  br i1 {due}, label %auto_upd_{idx}, label %err_auto_{idx}\n"));
            out.push_str(&format!("err_auto_{idx}:\n  ret i64 16\n"));
            out.push_str(&format!("auto_upd_{idx}:\n"));
            let next_ts = match &func.automated_interval {
                Some(iv) => {
                    let iv_reg = ctx.lower_val(&mut out, iv);
                    let pair = ctx.fresh("auto_pair");
                    let nreg = ctx.fresh("auto_next");
                    let ov = ctx.fresh("auto_ov");
                    out.push_str(&format!(
                        "  {pair} = call {{ i128, i1 }} @llvm.uadd.with.overflow.i128(i128 {now_reg}, i128 {iv_reg})\n"
                    ));
                    out.push_str(&format!("  {nreg} = extractvalue {{ i128, i1 }} {pair}, 0\n"));
                    out.push_str(&format!("  {ov} = extractvalue {{ i128, i1 }} {pair}, 1\n"));
                    out.push_str(&format!("  br i1 {ov}, label %err_auto_ov_{idx}, label %auto_set_{idx}\n"));
                    out.push_str(&format!("err_auto_ov_{idx}:\n  ret i64 11\n"));
                    out.push_str(&format!("auto_set_{idx}:\n"));
                    nreg
                }
                None => now_reg,
            };
            let arc = ctx.fresh("auto_rc");
            out.push_str(&format!(
                "  {arc} = call i64 @zork_kv_set(ptr %data, i64 %data_len, i128 {lr_key}, i128 {next_ts})\n"
            ));
            ctx.check_rc(&mut out, &arc);
        }

        // Lower CFG blocks and terminators (including sol_set_return_data for view/return values)
        ctx.lower_blocks(&mut out, &func.blocks);
        out.push_str("}\n\n");
    }

    // Solana BPF/SBF entrypoint: walk serialized accounts, hash signers, verify owner/writable, and dispatch
    out.push_str("define i64 @entrypoint(ptr %input) nounwind {\n");
    out.push_str("entry:\n");
    out.push_str("  %signers = alloca [512 x i8], align 8\n");
    out.push_str("  %acct_infos = alloca [896 x i8], align 8\n");
    out.push_str("  %caller_slot = alloca i128, align 8\n");
    out.push_str("  %caller_pk_slot = alloca ptr, align 8\n");
    out.push_str("  %has_signer_slot = alloca i1, align 1\n");
    out.push_str("  %num_signers_slot = alloca i64, align 8\n");
    out.push_str("  %state_data_slot = alloca ptr, align 8\n");
    out.push_str("  %state_writable_slot = alloca i1, align 1\n");
    out.push_str("  %state_owner_slot = alloca ptr, align 8\n");
    out.push_str("  %input_null = icmp eq ptr %input, null\n");
    out.push_str("  br i1 %input_null, label %null_input, label %check_num_accts\n");
    out.push_str("null_input:\n  ret i64 1\n");
    out.push_str("check_num_accts:\n");
    out.push_str("  %num_accounts = load i64, ptr %input, align 1\n");
    out.push_str("  %has_accounts = icmp sgt i64 %num_accounts, 0\n");
    out.push_str("  br i1 %has_accounts, label %check_max_accts, label %no_accounts\n");
    out.push_str("no_accounts:\n  ret i64 2\n");
    out.push_str("check_max_accts:\n");
    out.push_str("  %within_max_accts = icmp ule i64 %num_accounts, 16\n");
    out.push_str("  br i1 %within_max_accts, label %walk_init, label %too_many_accounts\n");
    out.push_str("too_many_accounts:\n  ret i64 1\n");
    out.push_str("walk_init:\n");
    out.push_str("  store i128 0, ptr %caller_slot, align 8\n");
    out.push_str("  store ptr null, ptr %caller_pk_slot, align 8\n");
    out.push_str("  store i1 0, ptr %has_signer_slot, align 1\n");
    out.push_str("  store i64 0, ptr %num_signers_slot, align 8\n");
    out.push_str("  store ptr null, ptr %state_data_slot, align 8\n");
    out.push_str("  store i1 0, ptr %state_writable_slot, align 1\n");
    out.push_str("  store ptr null, ptr %state_owner_slot, align 8\n");
    out.push_str("  %start_off = add i64 0, 8\n");
    out.push_str("  br label %walk_cond\n");
    out.push_str("walk_cond:\n");
    out.push_str("  %i = phi i64 [ 0, %walk_init ], [ %i_next, %walk_step_end ]\n");
    out.push_str("  %off = phi i64 [ %start_off, %walk_init ], [ %off_next, %walk_step_end ]\n");
    out.push_str("  %more = icmp slt i64 %i, %num_accounts\n");
    out.push_str("  br i1 %more, label %walk_body, label %read_ix\n");
    out.push_str("walk_body:\n");
    out.push_str("  %acct_ptr = getelementptr i8, ptr %input, i64 %off\n");
    out.push_str("  %dup = load i8, ptr %acct_ptr, align 1\n");
    out.push_str("  %is_new = icmp eq i8 %dup, -1\n");
    out.push_str("  br i1 %is_new, label %walk_new, label %walk_dup\n");
    out.push_str("walk_dup:\n");
    out.push_str("  %dup_in_range = icmp ult i64 %i, 16\n");
    out.push_str("  br i1 %dup_in_range, label %copy_dup, label %walk_dup_end\n");
    out.push_str("copy_dup:\n");
    out.push_str("  %dup_idx = zext i8 %dup to i64\n");
    out.push_str("  %dup_src_ok = icmp ult i64 %dup_idx, %i\n");
    out.push_str("  br i1 %dup_src_ok, label %do_copy_dup, label %walk_dup_end\n");
    out.push_str("do_copy_dup:\n");
    out.push_str("  %dsrc_off = mul i64 %dup_idx, 56\n");
    out.push_str("  %ddst_off = mul i64 %i, 56\n");
    out.push_str("  %dsrc_p = getelementptr i8, ptr %acct_infos, i64 %dsrc_off\n");
    out.push_str("  %ddst_p = getelementptr i8, ptr %acct_infos, i64 %ddst_off\n");
    out.push_str("  br label %dup_copy_loop\n");
    out.push_str("dup_copy_loop:\n");
    out.push_str("  %dci = phi i64 [ 0, %do_copy_dup ], [ %dci_next, %dup_copy_loop ]\n");
    out.push_str("  %dsb_p = getelementptr i8, ptr %dsrc_p, i64 %dci\n");
    out.push_str("  %ddb_p = getelementptr i8, ptr %ddst_p, i64 %dci\n");
    out.push_str("  %dcv = load i64, ptr %dsb_p, align 8\n");
    out.push_str("  store i64 %dcv, ptr %ddb_p, align 8\n");
    out.push_str("  %dci_next = add i64 %dci, 8\n");
    out.push_str("  %dcmore = icmp ult i64 %dci_next, 56\n");
    out.push_str("  br i1 %dcmore, label %dup_copy_loop, label %walk_dup_end\n");
    out.push_str("walk_dup_end:\n");
    out.push_str("  %off_dup = add i64 %off, 8\n");
    out.push_str("  br label %walk_step_end\n");
    out.push_str("walk_new:\n");
    out.push_str("  %signer_ptr = getelementptr i8, ptr %acct_ptr, i64 1\n");
    out.push_str("  %signer_byte = load i8, ptr %signer_ptr, align 1\n");
    out.push_str("  %is_signer = icmp ne i8 %signer_byte, 0\n");
    out.push_str("  %writable_ptr = getelementptr i8, ptr %acct_ptr, i64 2\n");
    out.push_str("  %writable_byte = load i8, ptr %writable_ptr, align 1\n");
    out.push_str("  %is_writable = icmp ne i8 %writable_byte, 0\n");
    out.push_str("  %exec_ptr = getelementptr i8, ptr %acct_ptr, i64 3\n");
    out.push_str("  %exec_byte = load i8, ptr %exec_ptr, align 1\n");
    out.push_str("  %key_ptr = getelementptr i8, ptr %acct_ptr, i64 8\n");
    out.push_str("  %owner_ptr = getelementptr i8, ptr %acct_ptr, i64 40\n");
    out.push_str("  %lamp_ptr = getelementptr i8, ptr %acct_ptr, i64 72\n");
    out.push_str("  %dlen_off = add i64 %off, 80\n");
    out.push_str("  %dlen_ptr = getelementptr i8, ptr %input, i64 %dlen_off\n");
    out.push_str("  %dlen = load i64, ptr %dlen_ptr, align 1\n");
    out.push_str("  %after_hdr = add i64 %dlen_off, 8\n");
    out.push_str("  %data_ptr = getelementptr i8, ptr %input, i64 %after_hdr\n");
    out.push_str("  %ai_in_range = icmp ult i64 %i, 16\n");
    out.push_str("  br i1 %ai_in_range, label %save_acct_info, label %check_acct0\n");
    out.push_str("save_acct_info:\n");
    out.push_str("  %ai_off = mul i64 %i, 56\n");
    out.push_str("  %ai_p = getelementptr i8, ptr %acct_infos, i64 %ai_off\n");
    out.push_str("  store ptr %key_ptr, ptr %ai_p, align 8\n");
    out.push_str("  %ai_lamp_p = getelementptr i8, ptr %ai_p, i64 8\n");
    out.push_str("  store ptr %lamp_ptr, ptr %ai_lamp_p, align 8\n");
    out.push_str("  %ai_dlen_p = getelementptr i8, ptr %ai_p, i64 16\n");
    out.push_str("  store i64 %dlen, ptr %ai_dlen_p, align 8\n");
    out.push_str("  %ai_data_p = getelementptr i8, ptr %ai_p, i64 24\n");
    out.push_str("  store ptr %data_ptr, ptr %ai_data_p, align 8\n");
    out.push_str("  %ai_own_p = getelementptr i8, ptr %ai_p, i64 32\n");
    out.push_str("  store ptr %owner_ptr, ptr %ai_own_p, align 8\n");
    out.push_str("  %ai_rent_p = getelementptr i8, ptr %ai_p, i64 40\n");
    out.push_str("  store i64 0, ptr %ai_rent_p, align 8\n");
    out.push_str("  %ai_sig_p = getelementptr i8, ptr %ai_p, i64 48\n");
    out.push_str("  store i8 %signer_byte, ptr %ai_sig_p, align 1\n");
    out.push_str("  %ai_wrt_p = getelementptr i8, ptr %ai_p, i64 49\n");
    out.push_str("  store i8 %writable_byte, ptr %ai_wrt_p, align 1\n");
    out.push_str("  %ai_exe_p = getelementptr i8, ptr %ai_p, i64 50\n");
    out.push_str("  store i8 %exec_byte, ptr %ai_exe_p, align 1\n");
    out.push_str("  br label %check_acct0\n");
    out.push_str("check_acct0:\n");
    out.push_str("  %is_acct0 = icmp eq i64 %i, 0\n");
    out.push_str("  br i1 %is_acct0, label %save_acct0, label %check_signer\n");
    out.push_str("save_acct0:\n");
    out.push_str("  store ptr %data_ptr, ptr %state_data_slot, align 8\n");
    out.push_str("  store i1 %is_writable, ptr %state_writable_slot, align 1\n");
    out.push_str("  store ptr %owner_ptr, ptr %state_owner_slot, align 8\n");
    out.push_str("  br label %check_signer\n");
    out.push_str("check_signer:\n");
    out.push_str("  br i1 %is_signer, label %record_signer, label %advance_new\n");
    out.push_str("record_signer:\n");
    out.push_str("  %pk_hash = call i128 @zork_hash_pubkey(ptr %key_ptr)\n");
    out.push_str("  %already_has_signer = load i1, ptr %has_signer_slot, align 1\n");
    out.push_str("  br i1 %already_has_signer, label %push_signer, label %set_first_signer\n");
    out.push_str("set_first_signer:\n");
    out.push_str("  store i1 1, ptr %has_signer_slot, align 1\n");
    out.push_str("  store i128 %pk_hash, ptr %caller_slot, align 8\n");
    out.push_str("  store ptr %key_ptr, ptr %caller_pk_slot, align 8\n");
    out.push_str("  br label %push_signer\n");
    out.push_str("push_signer:\n");
    out.push_str("  %cur_ns = load i64, ptr %num_signers_slot, align 8\n");
    out.push_str("  %can_push = icmp ult i64 %cur_ns, 16\n");
    out.push_str("  br i1 %can_push, label %do_push_signer, label %advance_new\n");
    out.push_str("do_push_signer:\n");
    out.push_str("  %s_off = mul i64 %cur_ns, 32\n");
    out.push_str("  %s_elem = getelementptr i8, ptr %signers, i64 %s_off\n");
    out.push_str("  call void @zork_copy_pubkey32(ptr %s_elem, ptr %key_ptr)\n");
    out.push_str("  %next_ns = add i64 %cur_ns, 1\n");
    out.push_str("  store i64 %next_ns, ptr %num_signers_slot, align 8\n");
    out.push_str("  br label %advance_new\n");
    out.push_str("advance_new:\n");
    out.push_str("  %after_data = add i64 %after_hdr, %dlen\n");
    out.push_str("  %after_pad = add i64 %after_data, 10240\n");
    out.push_str("  %aligned_tmp = add i64 %after_pad, 7\n");
    out.push_str("  %aligned = and i64 %aligned_tmp, -8\n");
    out.push_str("  %off_new = add i64 %aligned, 8\n");
    out.push_str("  br label %walk_step_end\n");
    out.push_str("walk_step_end:\n");
    out.push_str("  %off_next = phi i64 [ %off_dup, %walk_dup_end ], [ %off_new, %advance_new ]\n");
    out.push_str("  %i_next = add i64 %i, 1\n");
    out.push_str("  br label %walk_cond\n");
    out.push_str("read_ix:\n");
    out.push_str("  %st_data_chk = load ptr, ptr %state_data_slot, align 8\n");
    out.push_str("  %st_owner_chk = load ptr, ptr %state_owner_slot, align 8\n");
    out.push_str("  %data_null = icmp eq ptr %st_data_chk, null\n");
    out.push_str("  %owner_null = icmp eq ptr %st_owner_chk, null\n");
    out.push_str("  %missing_state = or i1 %data_null, %owner_null\n");
    out.push_str("  br i1 %missing_state, label %no_accounts, label %check_ix_len\n");
    out.push_str("check_ix_len:\n");
    out.push_str("  %ixlen_ptr = getelementptr i8, ptr %input, i64 %off\n");
    out.push_str("  %ixlen = load i64, ptr %ixlen_ptr, align 1\n");
    out.push_str("  %has_ix = icmp sgt i64 %ixlen, 0\n");
    out.push_str("  br i1 %has_ix, label %check_owner_init, label %no_ix\n");
    out.push_str("no_ix:\n  ret i64 3\n");
    out.push_str("check_owner_init:\n");
    out.push_str("  %ixdata_off = add i64 %off, 8\n");
    out.push_str("  %ixdata_ptr = getelementptr i8, ptr %input, i64 %ixdata_off\n");
    out.push_str("  %program_id = getelementptr i8, ptr %ixdata_ptr, i64 %ixlen\n");
    out.push_str("  br label %owner_loop\n");
    out.push_str("owner_loop:\n");
    out.push_str("  %oi = phi i64 [ 0, %check_owner_init ], [ %oi_next, %owner_next ]\n");
    out.push_str("  %oi_more = icmp ult i64 %oi, 32\n");
    out.push_str("  br i1 %oi_more, label %owner_cmp, label %dispatch\n");
    out.push_str("owner_cmp:\n");
    out.push_str("  %so_p = getelementptr i8, ptr %st_owner_chk, i64 %oi\n");
    out.push_str("  %pid_p = getelementptr i8, ptr %program_id, i64 %oi\n");
    out.push_str("  %so_b = load i8, ptr %so_p, align 1\n");
    out.push_str("  %pid_b = load i8, ptr %pid_p, align 1\n");
    out.push_str("  %ob_eq = icmp eq i8 %so_b, %pid_b\n");
    out.push_str("  br i1 %ob_eq, label %owner_next, label %bad_owner\n");
    out.push_str("owner_next:\n");
    out.push_str("  %oi_next = add i64 %oi, 1\n");
    out.push_str("  br label %owner_loop\n");
    out.push_str("bad_owner:\n  ret i64 8\n");
    out.push_str("dispatch:\n");
    out.push_str("  %acct0_hdr = getelementptr i8, ptr %input, i64 8\n");
    out.push_str("  %acct0_dup = load i8, ptr %acct0_hdr, align 1\n");
    out.push_str("  %acct0_is_new = icmp eq i8 %acct0_dup, -1\n");
    out.push_str("  br i1 %acct0_is_new, label %load_acct0, label %no_accounts\n");
    out.push_str("load_acct0:\n");
    out.push_str("  %acct0_dlen_ptr = getelementptr i8, ptr %input, i64 88\n");
    out.push_str("  %acct0_dlen = load i64, ptr %acct0_dlen_ptr, align 1\n");
    out.push_str("  %acct0_data = getelementptr i8, ptr %input, i64 96\n");
    out.push_str("  %caller_val = load i128, ptr %caller_slot, align 8\n");
    out.push_str("  %caller_pk_val = load ptr, ptr %caller_pk_slot, align 8\n");
    out.push_str("  %has_signer_val = load i1, ptr %has_signer_slot, align 1\n");
    out.push_str("  %num_signers_val = load i64, ptr %num_signers_slot, align 8\n");
    out.push_str("  %state_writable_val = load i1, ptr %state_writable_slot, align 1\n");
    out.push_str("  %disc = load i8, ptr %ixdata_ptr, align 1\n");
    out.push_str("  switch i8 %disc, label %invalid [\n");
    for (idx, func) in mir.functions.iter().enumerate() {
        out.push_str(&format!("    i8 {idx}, label %dispatch_{}\n", func.name));
    }
    if mir.init.is_some() {
        let init_disc = mir.functions.len();
        out.push_str(&format!("    i8 {init_disc}, label %dispatch_init\n"));
    }
    out.push_str("  ]\n");
    for func in &mir.functions {
        let sym = format!("zork_{}_{}", mir.name.to_lowercase(), func.name);
        if func.is_action {
            out.push_str(&format!(
                "dispatch_{}:\n  br i1 %state_writable_val, label %do_dispatch_{}, label %not_writable\ndo_dispatch_{}:\n  %rc_{} = call i64 @{sym}(ptr %input, i64 %num_accounts, ptr %acct0_data, i64 %acct0_dlen, ptr %ixdata_ptr, i64 %ixlen, i128 %caller_val, ptr %caller_pk_val, i1 %has_signer_val, ptr %signers, i64 %num_signers_val, ptr %program_id, ptr %acct_infos)\n  ret i64 %rc_{}\n",
                func.name, func.name, func.name, func.name, func.name
            ));
        } else {
            out.push_str(&format!(
                "dispatch_{}:\n  %rc_{} = call i64 @{sym}(ptr %input, i64 %num_accounts, ptr %acct0_data, i64 %acct0_dlen, ptr %ixdata_ptr, i64 %ixlen, i128 %caller_val, ptr %caller_pk_val, i1 %has_signer_val, ptr %signers, i64 %num_signers_val, ptr %program_id, ptr %acct_infos)\n  ret i64 %rc_{}\n",
                func.name, func.name, func.name
            ));
        }
    }
    if mir.init.is_some() {
        let sym = format!("zork_{}_init", mir.name.to_lowercase());
        out.push_str(&format!(
            "dispatch_init:\n  br i1 %state_writable_val, label %do_dispatch_init, label %not_writable\ndo_dispatch_init:\n  %rc_init = call i64 @{sym}(ptr %input, i64 %num_accounts, ptr %acct0_data, i64 %acct0_dlen, ptr %ixdata_ptr, i64 %ixlen, i128 %caller_val, ptr %caller_pk_val, i1 %has_signer_val, ptr %signers, i64 %num_signers_val, ptr %program_id, ptr %acct_infos)\n  ret i64 %rc_init\n"
        ));
    }
    out.push_str("not_writable:\n  ret i64 7\n");
    out.push_str("invalid:\n  ret i64 15\n");
    out.push_str("}\n");
    out
}
