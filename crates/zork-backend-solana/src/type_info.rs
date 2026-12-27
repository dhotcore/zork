//! Type inference, PDA seed resolution, literal validation, and shared Solana constants.

use std::collections::{BTreeMap, BTreeSet};
use zork_ir::mir::{MirBinOp, MirFunction, MirModule, MirStmt, MirTerminator, MirType, MirValue};

pub(crate) const INIT_KEY: u128 = 0x5a4f_524b_494e_4954_5a4f_524b_494e_4955; // "ZORKINITZORKINIT" | 1
pub(crate) const OWNER_KEY: u128 = 0x5a4f_524b_4f57_4e53_5a4f_524b_4f57_4e53; // "ZORKOWNSZORKOWNS" | 1
pub(crate) const CALLER_KEY_SEED: u128 = 0x4341_4c4c_4552_0001_4341_4c4c_4552_0001;
pub(crate) const PUBKEY_HI_TAG: u128 = 0x5055_4232_5055_4232_5055_4232_5055_4233; // "PUB2PUB2PUB2PUB2" | 1
pub(crate) const BYTES_CHUNK_TAG: u128 = 0x4259_5445_4348_554e_4b5f_5441_4730_3031; // "BYTECHUNK_TAG001" | 1
pub(crate) const MAX_BYTES_LEN: usize = 256;

/// Parse a decimal or hex integer literal (optionally negative for signed types) into 32-byte LE.
/// Enforces exact `u256` (`0..=2^256-1`) or two's-complement `i256` (`-2^255..=2^255-1`) range.
pub(crate) fn parse_int_256_le_bytes(digits: &str, is_signed: bool, full_lit: &str) -> [u8; 32] {
    let trimmed = digits.trim();
    let (negative, mag_str) = if let Some(rest) = trimmed.strip_prefix('-') {
        if !is_signed {
            panic!("Solana backend: negative integer literal '{full_lit}' is invalid for unsigned type u256");
        }
        (true, rest.trim())
    } else {
        (false, trimmed)
    };
    let clean = mag_str.replace('_', "");
    let mut bytes = [0u8; 32]; // little-endian magnitude
    if let Some(hex) = clean.strip_prefix("0x").or_else(|| clean.strip_prefix("0X")) {
        if hex.is_empty() {
            panic!("Solana backend: invalid integer literal '{full_lit}'");
        }
        let mut nibbles: Vec<u8> = Vec::with_capacity(hex.len());
        for ch in hex.bytes() {
            let n = match ch {
                b'0'..=b'9' => ch - b'0',
                b'a'..=b'f' => ch - b'a' + 10,
                b'A'..=b'F' => ch - b'A' + 10,
                _ => panic!("Solana backend: invalid hex integer literal '{full_lit}'"),
            };
            nibbles.push(n);
        }
        let mut bi = 0usize;
        let mut idx = nibbles.len();
        while idx > 0 {
            let lo = nibbles[idx - 1];
            idx -= 1;
            let hi = if idx > 0 {
                idx -= 1;
                nibbles[idx]
            } else {
                0
            };
            let val = (hi << 4) | lo;
            if bi >= 32 {
                if val != 0 {
                    panic!("Solana backend: integer literal '{full_lit}' exceeds 256-bit range");
                }
            } else {
                bytes[bi] = val;
            }
            bi += 1;
        }
    } else {
        if clean.is_empty() {
            panic!("Solana backend: invalid integer literal '{full_lit}'");
        }
        for ch in clean.bytes() {
            if !ch.is_ascii_digit() {
                panic!("Solana backend: invalid decimal integer literal '{full_lit}'");
            }
            let mut carry = (ch - b'0') as u16;
            for b in &mut bytes {
                let prod = (*b as u16) * 10 + carry;
                *b = (prod & 0xff) as u8;
                carry = prod >> 8;
            }
            if carry != 0 {
                panic!("Solana backend: integer literal '{full_lit}' exceeds 256-bit range");
            }
        }
    }
    if is_signed {
        let sign_bit = (bytes[31] & 0x80) != 0;
        if negative {
            // Two's complement negate: ~bytes + 1
            let is_min = sign_bit
                && bytes[31] == 0x80
                && bytes[..31].iter().all(|&b| b == 0);
            if sign_bit && !is_min {
                panic!("Solana backend: integer literal '{full_lit}' exceeds i256 range");
            }
            let mut carry = 1u16;
            for b in &mut bytes {
                let sum = ((!*b) as u16) + carry;
                *b = (sum & 0xff) as u8;
                carry = sum >> 8;
            }
        } else if sign_bit {
            panic!("Solana backend: integer literal '{full_lit}' exceeds i256 range");
        }
    }
    bytes
}

pub(crate) fn literal_int_seed_bytes(num: &str) -> Vec<u8> {
    let (digits, suffix) = zork_ir::mir::split_int_suffix(num);
    if let Some("u256") = suffix {
        return parse_int_256_le_bytes(digits, false, num).to_vec();
    }
    if let Some("i256") = suffix {
        return parse_int_256_le_bytes(digits, true, num).to_vec();
    }
    let (suffix_len, is_signed, bits): (Option<usize>, bool, u16) = match suffix {
        Some("u8") => (Some(1), false, 8),
        Some("i8") => (Some(1), true, 8),
        Some("u16") => (Some(2), false, 16),
        Some("i16") => (Some(2), true, 16),
        Some("u32") => (Some(4), false, 32),
        Some("i32") => (Some(4), true, 32),
        Some("u64") => (Some(8), false, 64),
        Some("i64") => (Some(8), true, 64),
        Some("u128") => (Some(16), false, 128),
        Some("i128") => (Some(16), true, 128),
        _ => (None, false, 0),
    };
    if let Some(nbytes) = suffix_len {
        let trimmed = digits.trim();
        let v: u128 = if is_signed {
            let signed_v: i128 = if let Some(neg_hex) =
                trimmed.strip_prefix("-0x").or_else(|| trimmed.strip_prefix("-0X"))
            {
                let mag = u128::from_str_radix(neg_hex, 16).unwrap_or_else(|_| {
                    panic!("Solana backend: integer literal '{num}' exceeds i{bits} range")
                });
                if mag == (1u128 << 127) {
                    i128::MIN
                } else {
                    i128::try_from(mag).map(|x| -x).unwrap_or_else(|_| {
                        panic!("Solana backend: integer literal '{num}' exceeds i{bits} range")
                    })
                }
            } else if let Some(hex) =
                trimmed.strip_prefix("0x").or_else(|| trimmed.strip_prefix("0X"))
            {
                let mag = u128::from_str_radix(hex, 16).unwrap_or_else(|_| {
                    panic!("Solana backend: integer literal '{num}' exceeds i{bits} range")
                });
                i128::try_from(mag).unwrap_or_else(|_| {
                    panic!("Solana backend: integer literal '{num}' exceeds i{bits} range")
                })
            } else {
                trimmed.parse::<i128>().unwrap_or_else(|_| {
                    panic!("Solana backend: integer literal '{num}' exceeds i{bits} range")
                })
            };
            if bits < 128 {
                let (min_v, max_v) = signed_bounds(bits);
                if signed_v < min_v || signed_v > max_v {
                    panic!(
                        "Solana backend: integer literal '{num}' out of range for i{bits} ({min_v}..={max_v})"
                    );
                }
            }
            signed_v as u128
        } else {
            if trimmed.starts_with('-') {
                panic!("Solana backend: negative integer literal '{num}' is invalid for unsigned type u{bits}");
            }
            let u = parse_u128_lit(digits);
            if bits < 128 {
                let max_v = unsigned_max(bits);
                if u > max_v {
                    panic!(
                        "Solana backend: integer literal '{num}' out of range for u{bits} (0..={max_v})"
                    );
                }
            }
            u
        };
        return v.to_le_bytes()[..nbytes].to_vec();
    }
    let v = parse_u128_lit(digits);
    if v <= u64::MAX as u128 {
        (v as u64).to_le_bytes().to_vec()
    } else {
        v.to_le_bytes().to_vec()
    }
}

pub(crate) fn param_wire_size(ty: &MirType) -> usize {
    match ty {
        MirType::Record(_) => 0,
        MirType::Address => 32,
        _ => 16,
    }
}

pub(crate) fn literal_seed_bytes(seeds: &[MirValue]) -> Option<Vec<Vec<u8>>> {
    if seeds.is_empty() {
        return None;
    }
    let mut out = Vec::with_capacity(seeds.len());
    for s in seeds {
        match s {
            MirValue::Str(lit) => out.push(lit.as_bytes().to_vec()),
            MirValue::Int(num) => out.push(literal_int_seed_bytes(num)),
            _ => return None,
        }
    }
    Some(out)
}

pub(crate) fn all_literal_pda_seeds(mir: &MirModule) -> Vec<(String, Vec<Vec<u8>>)> {
    let mut out = Vec::new();
    for (rec_name, seeds) in &mir.record_seeds {
        if let Some(bytes) = literal_seed_bytes(seeds) {
            out.push((rec_name.clone(), bytes));
        }
    }
    out
}

pub(crate) fn first_literal_pda_seeds(mir: &MirModule) -> Option<(String, Vec<Vec<u8>>)> {
    all_literal_pda_seeds(mir).into_iter().next()
}


pub(crate) fn format_byte_slice_rs(bytes: &[u8]) -> String {
    let items: Vec<String> = bytes.iter().map(|b| format!("{b}u8")).collect();
    format!("&[{}]", items.join(", "))
}

pub(crate) fn is_bytes_type(ty: &MirType) -> bool {
    matches!(ty, MirType::String | MirType::Bytes)
}

pub(crate) fn func_has_dynamic_params(func: &MirFunction) -> bool {
    func.params.iter().any(|(_, ty, _)| is_bytes_type(ty))
}

pub(crate) fn mir_value_mentions_bytes(val: &MirValue, ty_info: &FunctionTypeInfo<'_>) -> bool {
    if ty_info.is_bytes_val(val) {
        return true;
    }
    match val {
        MirValue::Index { base, index } => {
            mir_value_mentions_bytes(base, ty_info) || mir_value_mentions_bytes(index, ty_info)
        }
        MirValue::Not(inner) => mir_value_mentions_bytes(inner, ty_info),
        MirValue::Binary { lhs, rhs, .. } => {
            mir_value_mentions_bytes(lhs, ty_info) || mir_value_mentions_bytes(rhs, ty_info)
        }
        MirValue::MapLiteral(entries) => entries.iter().any(|(k, v)| {
            mir_value_mentions_bytes(k, ty_info) || mir_value_mentions_bytes(v, ty_info)
        }),
        _ => false,
    }
}

pub(crate) fn func_has_bytes_ops(func: &MirFunction, ty_info: &FunctionTypeInfo<'_>) -> bool {
    if is_bytes_type(&func.ret_ty) || func_has_dynamic_params(func) {
        return true;
    }
    if ty_info.var_types.values().any(is_bytes_type) {
        return true;
    }
    for bb in &func.blocks {
        for stmt in &bb.stmts {
            match stmt {
                MirStmt::Require { cond, .. } => {
                    if mir_value_mentions_bytes(cond, ty_info) {
                        return true;
                    }
                }
                MirStmt::Assign { target, value } => {
                    if mir_value_mentions_bytes(target, ty_info) || mir_value_mentions_bytes(value, ty_info) {
                        return true;
                    }
                }
                MirStmt::CheckedBinOp { lhs, rhs, ty, .. }
                    if is_bytes_type(ty)
                        || mir_value_mentions_bytes(lhs, ty_info)
                        || mir_value_mentions_bytes(rhs, ty_info) =>
                {
                    return true;
                }
                MirStmt::Emit { args, .. }
                    if args.iter().any(|a| mir_value_mentions_bytes(a, ty_info)) =>
                {
                    return true;
                }
                _ => {}
            }
        }
        match &bb.terminator {
            MirTerminator::Return(Some(v)) | MirTerminator::Branch { cond: v, .. }
                if mir_value_mentions_bytes(v, ty_info) =>
            {
                return true;
            }
            _ => {}
        }
    }
    false
}

pub(crate) fn collect_str_lits_from_val(val: &MirValue, map: &mut BTreeMap<String, (String, usize)>) {
    match val {
        MirValue::Str(s) => {
            if !map.contains_key(s) {
                let id = map.len();
                map.insert(s.clone(), (format!("@.zstr_{id}"), s.len()));
            }
        }
        MirValue::Index { base, index } => {
            collect_str_lits_from_val(base, map);
            collect_str_lits_from_val(index, map);
        }
        MirValue::Not(inner) => collect_str_lits_from_val(inner, map),
        MirValue::Binary { lhs, rhs, .. } => {
            collect_str_lits_from_val(lhs, map);
            collect_str_lits_from_val(rhs, map);
        }
        MirValue::MapLiteral(entries) => {
            for (k, v) in entries {
                collect_str_lits_from_val(k, map);
                collect_str_lits_from_val(v, map);
            }
        }
        _ => {}
    }
}

pub(crate) fn collect_str_lits_from_func(func: &MirFunction, map: &mut BTreeMap<String, (String, usize)>) {
    for bb in &func.blocks {
        for stmt in &bb.stmts {
            match stmt {
                MirStmt::Require { cond, .. } => collect_str_lits_from_val(cond, map),
                MirStmt::Assign { target, value } => {
                    collect_str_lits_from_val(target, map);
                    collect_str_lits_from_val(value, map);
                }
                MirStmt::CheckedBinOp { lhs, rhs, .. } => {
                    collect_str_lits_from_val(lhs, map);
                    collect_str_lits_from_val(rhs, map);
                }
                MirStmt::Emit { args, .. } => {
                    for arg in args {
                        collect_str_lits_from_val(arg, map);
                    }
                }
                _ => {}
            }
        }
        match &bb.terminator {
            MirTerminator::Return(Some(v)) | MirTerminator::Branch { cond: v, .. } => {
                collect_str_lits_from_val(v, map);
            }
            _ => {}
        }
    }
}

pub(crate) fn func_has_external_call(func: &MirFunction) -> bool {
    func.blocks
        .iter()
        .any(|bb| bb.stmts.iter().any(|s| matches!(s, MirStmt::ExternalCall { .. })))
}

/// Deterministic 128-bit dual-hash key (matches the runtime helper emitted in SBF Rust code).
/// Combines FNV-1a (low 64 bits) with an orthogonal SplitMix/golden-ratio mix (high 64 bits).
/// Always sets the lowest bit to 1 so keys are never equal to the empty-slot sentinel `0u128`.
pub(crate) fn const_hash_key_128(s: &str) -> u128 {
    let mut lo: u64 = 0xcbf29ce484222325;
    let mut hi: u64 = 0x84222325cbf29ce4;
    for b in s.as_bytes() {
        lo ^= *b as u64;
        lo = lo.wrapping_mul(0x100000001b3);
        hi ^= (*b as u64).wrapping_add(0x9e3779b97f4a7c15);
        hi = hi.rotate_left(13).wrapping_mul(0xbf58476d1ce4e5b9);
    }
    hi ^= lo.rotate_right(17);
    hi = hi.wrapping_mul(0x94d049bb133111eb);
    (((hi as u128) << 64) | (lo as u128)) | 1
}

pub(crate) fn try_parse_u128_lit(s: &str) -> Result<u128, String> {
    let (trimmed, _) = zork_ir::mir::split_int_suffix(s);
    if let Some(neg_hex) = trimmed.strip_prefix("-0x").or_else(|| trimmed.strip_prefix("-0X")) {
        u128::from_str_radix(neg_hex, 16)
            .map(u128::wrapping_neg)
            .map_err(|_| format!("Solana backend: integer literal '{trimmed}' exceeds u128 range"))
    } else if let Some(hex) = trimmed.strip_prefix("0x").or_else(|| trimmed.strip_prefix("0X")) {
        u128::from_str_radix(hex, 16)
            .map_err(|_| format!("Solana backend: integer literal '{trimmed}' exceeds u128 range"))
    } else if trimmed.starts_with('-') {
        trimmed
            .parse::<i128>()
            .map(|v| v as u128)
            .map_err(|_| format!("Solana backend: integer literal '{trimmed}' exceeds i128 range"))
    } else if let Ok(v) = trimmed.parse::<u128>() {
        Ok(v)
    } else {
        Err(format!(
            "Solana backend: invalid or overflowing integer literal '{trimmed}' (exceeds u128 range)"
        ))
    }
}

pub(crate) fn parse_u128_lit(s: &str) -> u128 {
    try_parse_u128_lit(s).unwrap_or_else(|e| panic!("{e}"))
}

pub(crate) fn validate_solana_int_literals_in_val(val: &MirValue, context: &str) -> Result<(), String> {
    match val {
        MirValue::Int(s) => {
            try_parse_u128_lit(s).map_err(|e| format!("{e} (in {context})"))?;
        }
        MirValue::Field { .. }
        | MirValue::Local(_)
        | MirValue::Bool(_)
        | MirValue::Str(_)
        | MirValue::Caller
        | MirValue::Owner => {}
        MirValue::Index { base, index } => {
            validate_solana_int_literals_in_val(base, context)?;
            validate_solana_int_literals_in_val(index, context)?;
        }
        MirValue::MapLiteral(entries) => {
            for (k, v) in entries {
                validate_solana_int_literals_in_val(k, context)?;
                validate_solana_int_literals_in_val(v, context)?;
            }
        }
        MirValue::ArrayLiteral(elems) => {
            for e in elems {
                validate_solana_int_literals_in_val(e, context)?;
            }
        }
        MirValue::Not(inner) | MirValue::BitNot { inner, .. } => {
            validate_solana_int_literals_in_val(inner, context)?
        }
        MirValue::Binary { lhs, rhs, .. } => {
            validate_solana_int_literals_in_val(lhs, context)?;
            validate_solana_int_literals_in_val(rhs, context)?;
        }
    }
    Ok(())
}

pub(crate) fn signed_bounds(bits: u16) -> (i128, i128) {
    debug_assert!(bits > 0 && bits < 128);
    let min_val = -(1i128 << (bits - 1));
    let max_val = (1i128 << (bits - 1)) - 1;
    (min_val, max_val)
}

pub(crate) fn unsigned_max(bits: u16) -> u128 {
    debug_assert!(bits > 0 && bits < 128);
    (1u128 << bits) - 1
}

pub(crate) fn sanitize_ident(name: &str) -> String {
    let mut out = String::with_capacity(name.len() + 2);
    for ch in name.chars() {
        if ch.is_ascii_alphanumeric() || ch == '_' {
            out.push(ch);
        } else {
            out.push('_');
        }
    }
    if out.is_empty() || out.chars().next().is_some_and(|c| c.is_ascii_digit()) {
        out.insert(0, '_');
    }
    match out.as_str() {
        "as" | "async" | "await" | "break" | "const" | "continue" | "crate" | "dyn"
        | "else" | "enum" | "extern" | "false" | "fn" | "for" | "if" | "impl" | "in"
        | "let" | "loop" | "match" | "mod" | "move" | "mut" | "pub" | "ref" | "return"
        | "self" | "Self" | "static" | "struct" | "super" | "trait" | "true" | "type"
        | "unsafe" | "use" | "where" | "while" | "data" | "data_len" | "accts" | "num_accts"
        | "ix_data" | "ix_len" | "caller" | "has_signer" | "input" | "key" | "val" => {
            format!("z_{out}")
        }
        _ => out,
    }
}

pub(crate) fn build_record_param_map(func: &MirFunction) -> BTreeMap<String, String> {
    let mut map = BTreeMap::new();
    for (name, ty, _) in &func.params {
        if let MirType::Record(rec_name) = ty {
            map.insert(name.clone(), rec_name.clone());
        }
    }
    map
}

#[allow(clippy::too_many_arguments)]
pub(crate) fn propagate_expected_map_value(
    val: &MirValue,
    expected_val_ty: &MirType,
    local_defs: &BTreeMap<String, Vec<MirValue>>,
    rec_map: &BTreeMap<String, String>,
    var_types: &BTreeMap<String, MirType>,
    field_types: &mut BTreeMap<(String, String), MirType>,
    visited: &mut BTreeSet<String>,
    allow_default_key: bool,
) -> bool {
    match val {
        MirValue::Index { base, index } => {
            if let MirValue::Field { base: rbase, field } = base.as_ref() {
                let rec = rec_map.get(rbase).cloned().unwrap_or_else(|| rbase.clone());
                let key = (rec, field.clone());
                if !field_types.contains_key(&key) {
                    let key_ty = match infer_val_type_with(index, rec_map, var_types, field_types, true) {
                        Some(t) => t,
                        None if allow_default_key => MirType::Uint(128),
                        None => return false,
                    };
                    field_types.insert(
                        key,
                        MirType::Map {
                            key: Box::new(key_ty),
                            value: Box::new(expected_val_ty.clone()),
                        },
                    );
                    return true;
                }
            }
            false
        }
        MirValue::Local(n) if visited.insert(n.clone()) => {
            let mut changed = false;
            if let Some(defs) = local_defs.get(n) {
                for def in defs {
                    changed |= propagate_expected_map_value(
                        def,
                        expected_val_ty,
                        local_defs,
                        rec_map,
                        var_types,
                        field_types,
                        visited,
                        allow_default_key,
                    );
                }
            }
            changed
        }
        _ => false,
    }
}

pub(crate) struct ModuleTypeInfo {
    pub(crate) field_types: BTreeMap<(String, String), MirType>,
    pub(crate) destroyed_records: BTreeSet<String>,
    pub(crate) singleton_records: BTreeSet<String>,
    pub(crate) seeded_records: BTreeSet<String>,
    pub(crate) error_codes: BTreeMap<String, u64>,
}

impl ModuleTypeInfo {
    pub(crate) fn from_mir(mir: &MirModule) -> Self {
        let mut field_types: BTreeMap<(String, String), MirType> = BTreeMap::new();
        let mut destroyed_records: BTreeSet<String> = BTreeSet::new();
        let singleton_records = mir.singleton_records.clone();
        let seeded_records: BTreeSet<String> = mir.record_seeds.keys().cloned().collect();
        let error_codes: BTreeMap<String, u64> = mir
            .errors
            .iter()
            .enumerate()
            .map(|(idx, e)| (e.name.clone(), 100 + idx as u64))
            .collect();

        let all_fns = mir.init.iter().chain(mir.functions.iter());
        for func in all_fns.clone() {
            let rec_map = build_record_param_map(func);
            for bb in &func.blocks {
                for stmt in &bb.stmts {
                    if let MirStmt::Destroy {
                        target: MirValue::Local(n),
                    } = stmt
                    {
                        if let Some(rec) = rec_map.get(n) {
                            destroyed_records.insert(rec.clone());
                        }
                    }
                }
            }
        }

        for allow_default_key in [false, true] {
            for _ in 0..16 {
                let mut changed = false;
                for func in mir.init.iter().chain(mir.functions.iter()) {
                    let rec_map = build_record_param_map(func);
                    let mut var_types: BTreeMap<String, MirType> = BTreeMap::new();
                    let mut local_defs: BTreeMap<String, Vec<MirValue>> = BTreeMap::new();
                    for (name, ty, _) in &func.params {
                        var_types.insert(name.clone(), ty.clone());
                    }
                    for bb in &func.blocks {
                        for stmt in &bb.stmts {
                            match stmt {
                                MirStmt::CheckedBinOp { dst, ty, .. } => {
                                    var_types.insert(dst.clone(), ty.clone());
                                }
                                MirStmt::Assign {
                                    target: MirValue::Local(n),
                                    value,
                                } => {
                                    local_defs.entry(n.clone()).or_default().push(value.clone());
                                }
                                _ => {}
                            }
                        }
                    }
                    let max_local_passes = local_defs.len().saturating_add(2);
                    for _ in 0..max_local_passes {
                        let mut local_changed = false;
                        for bb in &func.blocks {
                            for stmt in &bb.stmts {
                                match stmt {
                                    MirStmt::Assign { target, value } => {
                                        let vty = infer_val_type_with(value, &rec_map, &var_types, &field_types, true);
                                        match target {
                                            MirValue::Local(n) => {
                                                if let Some(t) = vty {
                                                    if !var_types.contains_key(n) {
                                                        var_types.insert(n.clone(), t);
                                                        local_changed = true;
                                                    }
                                                }
                                            }
                                            MirValue::Field { base, field } => {
                                                let rec = rec_map.get(base).cloned().unwrap_or_else(|| base.clone());
                                                let key = (rec, field.clone());
                                                if let Some(t) = vty {
                                                    if let std::collections::btree_map::Entry::Vacant(e) = field_types.entry(key) {
                                                        e.insert(t);
                                                        changed = true;
                                                    }
                                                } else if let Some(exp_ty) = field_types.get(&key).cloned() {
                                                    if matches!(exp_ty, MirType::Address | MirType::String | MirType::Bytes) {
                                                        let mut visited = BTreeSet::new();
                                                        if propagate_expected_map_value(
                                                            value,
                                                            &exp_ty,
                                                            &local_defs,
                                                            &rec_map,
                                                            &var_types,
                                                            &mut field_types,
                                                            &mut visited,
                                                            allow_default_key,
                                                        ) {
                                                            changed = true;
                                                        }
                                                    }
                                                }
                                            }
                                            MirValue::Index { base, index } => {
                                                if let MirValue::Field { base: rbase, field } = base.as_ref() {
                                                    let rec = rec_map.get(rbase).cloned().unwrap_or_else(|| rbase.clone());
                                                    let key = (rec, field.clone());
                                                    if let Some(t) = vty {
                                                        if matches!(t, MirType::Address | MirType::String | MirType::Bytes)
                                                            && !field_types.contains_key(&key)
                                                        {
                                                            let key_ty = match infer_val_type_with(index, &rec_map, &var_types, &field_types, true) {
                                                                Some(kt) => Some(kt),
                                                                None if allow_default_key => Some(MirType::Uint(128)),
                                                                None => None,
                                                            };
                                                            if let Some(kt) = key_ty {
                                                                field_types.insert(
                                                                    key,
                                                                    MirType::Map {
                                                                        key: Box::new(kt),
                                                                        value: Box::new(t),
                                                                    },
                                                                );
                                                                changed = true;
                                                            }
                                                        }
                                                    } else if let Some(MirType::Map { value: val_ty, .. }) = field_types.get(&key).cloned() {
                                                        if matches!(val_ty.as_ref(), MirType::Address | MirType::String | MirType::Bytes) {
                                                            let mut visited = BTreeSet::new();
                                                            if propagate_expected_map_value(
                                                                value,
                                                                val_ty.as_ref(),
                                                                &local_defs,
                                                                &rec_map,
                                                                &var_types,
                                                                &mut field_types,
                                                                &mut visited,
                                                                allow_default_key,
                                                            ) {
                                                                changed = true;
                                                            }
                                                        }
                                                    }
                                                }
                                            }
                                            _ => {}
                                        }
                                    }
                                    MirStmt::CheckedBinOp { lhs, rhs, ty, .. }
                                        if !matches!(ty, MirType::Bool | MirType::Unit) =>
                                    {
                                        for operand in [lhs, rhs] {
                                            if let MirValue::Field { base, field } = operand {
                                                let rec = rec_map.get(base).cloned().unwrap_or_else(|| base.clone());
                                                let key = (rec, field.clone());
                                                if let std::collections::btree_map::Entry::Vacant(e) = field_types.entry(key) {
                                                    e.insert(ty.clone());
                                                    changed = true;
                                                }
                                            }
                                        }
                                    }
                                    _ => {}
                                }
                            }
                            if matches!(func.ret_ty, MirType::Address | MirType::String | MirType::Bytes) {
                                if let MirTerminator::Return(Some(ret_val)) = &bb.terminator {
                                    let mut visited = BTreeSet::new();
                                    if propagate_expected_map_value(
                                        ret_val,
                                        &func.ret_ty,
                                        &local_defs,
                                        &rec_map,
                                        &var_types,
                                        &mut field_types,
                                        &mut visited,
                                        allow_default_key,
                                    ) {
                                        changed = true;
                                    }
                                }
                            }
                        }
                        if !local_changed {
                            break;
                        }
                    }
                }
                if !changed {
                    break;
                }
            }
        }

        Self {
            field_types,
            destroyed_records,
            singleton_records,
            seeded_records,
            error_codes,
        }
    }
}

pub(crate) struct FunctionTypeInfo<'a> {
    pub(crate) record_types: &'a BTreeMap<String, String>,
    pub(crate) var_types: BTreeMap<String, MirType>,
    pub(crate) field_types: &'a BTreeMap<(String, String), MirType>,
}

impl<'a> FunctionTypeInfo<'a> {
    pub(crate) fn from_func(
        func: &MirFunction,
        record_types: &'a BTreeMap<String, String>,
        field_types: &'a BTreeMap<(String, String), MirType>,
    ) -> Self {
        let mut var_types = BTreeMap::new();
        for (name, ty, _) in &func.params {
            var_types.insert(name.clone(), ty.clone());
        }
        for bb in &func.blocks {
            for stmt in &bb.stmts {
                if let MirStmt::CheckedBinOp { dst, ty, .. } = stmt {
                    var_types.insert(dst.clone(), ty.clone());
                }
            }
        }
        for _ in 0..8 {
            let mut changed = false;
            for bb in &func.blocks {
                for stmt in &bb.stmts {
                    if let MirStmt::Assign {
                        target: MirValue::Local(n),
                        value,
                    } = stmt
                    {
                        if !var_types.contains_key(n) {
                            if let Some(t) = infer_val_type_with(value, record_types, &var_types, field_types, false) {
                                var_types.insert(n.clone(), t);
                                changed = true;
                            }
                        }
                    }
                }
            }
            if !changed {
                break;
            }
        }
        Self {
            record_types,
            var_types,
            field_types,
        }
    }

    pub(crate) fn infer_val_type(&self, val: &MirValue) -> Option<MirType> {
        infer_val_type_with(val, self.record_types, &self.var_types, self.field_types, false)
    }

    pub(crate) fn is_signed_val(&self, val: &MirValue) -> bool {
        match val {
            MirValue::Int(s) => {
                let (digits, suffix) = zork_ir::mir::split_int_suffix(s);
                digits.starts_with('-')
                    || matches!(suffix.and_then(zork_ir::mir::int_suffix_to_mir_type), Some(MirType::Int(_)))
            }
            MirValue::Local(n) => matches!(self.var_types.get(n), Some(MirType::Int(_))),
            MirValue::Field { base, field } => {
                let rec = self.record_types.get(base).map(String::as_str).unwrap_or(base);
                matches!(self.field_types.get(&(rec.to_string(), field.clone())), Some(MirType::Int(_)))
            }
            MirValue::Index { .. } => matches!(self.infer_val_type(val), Some(MirType::Int(_))),
            MirValue::Binary {
                op: MirBinOp::Add | MirBinOp::Sub | MirBinOp::Mul | MirBinOp::Div | MirBinOp::Rem,
                lhs,
                rhs,
            } => self.is_signed_val(lhs) || self.is_signed_val(rhs),
            _ => false,
        }
    }

    pub(crate) fn is_address_val(&self, val: &MirValue) -> bool {
        matches!(self.infer_val_type(val), Some(MirType::Address))
    }

    pub(crate) fn is_bytes_val(&self, val: &MirValue) -> bool {
        matches!(self.infer_val_type(val), Some(MirType::String | MirType::Bytes))
    }

    pub(crate) fn resource_op_bits(&self, target: &MirValue, amount: &MirValue) -> Option<u16> {
        let ty = self.infer_val_type(target).or_else(|| self.infer_val_type(amount));
        match ty {
            Some(MirType::Uint(b)) | Some(MirType::Amount { bits: b, .. }) if b > 0 && b < 128 => Some(b),
            _ => None,
        }
    }
}

pub(crate) fn infer_val_type_with(
    val: &MirValue,
    record_types: &BTreeMap<String, String>,
    var_types: &BTreeMap<String, MirType>,
    field_types: &BTreeMap<(String, String), MirType>,
    strict_literals: bool,
) -> Option<MirType> {
    match val {
        MirValue::Bool(_) => Some(MirType::Bool),
        MirValue::Caller | MirValue::Owner => Some(MirType::Address),
        MirValue::Str(_) => Some(MirType::String),
        MirValue::Int(s) => {
            let _ = strict_literals;
            let (digits, suffix) = zork_ir::mir::split_int_suffix(s);
            if let Some(ty) = suffix.and_then(zork_ir::mir::int_suffix_to_mir_type) {
                Some(ty)
            } else if digits.starts_with('-') {
                Some(MirType::Int(128))
            } else {
                None
            }
        }
        MirValue::Local(n) => var_types.get(n).cloned(),
        MirValue::Field { base, field } => {
            let rec = record_types.get(base).map(String::as_str).unwrap_or(base);
            field_types.get(&(rec.to_string(), field.clone())).cloned()
        }
        MirValue::Index { base, .. } => {
            match infer_val_type_with(base, record_types, var_types, field_types, strict_literals)? {
                MirType::Map { value, .. } => Some(*value),
                MirType::Array { elem, .. } => Some(*elem),
                MirType::List(elem) => Some(*elem),
                _ => None,
            }
        }
        MirValue::Not(_) => Some(MirType::Bool),
        MirValue::BitNot { inner, ty } => {
            ty.clone().or_else(|| infer_val_type_with(inner, record_types, var_types, field_types, strict_literals))
        }
        MirValue::ArrayLiteral(elems) => {
            let elem = elems
                .first()
                .and_then(|e| infer_val_type_with(e, record_types, var_types, field_types, strict_literals))
                .unwrap_or(MirType::Uint(256));
            Some(MirType::Array {
                elem: Box::new(elem),
                len: elems.len() as u64,
            })
        }
        MirValue::Binary { op, lhs, rhs } => match op {
            MirBinOp::Eq
            | MirBinOp::NotEq
            | MirBinOp::Lt
            | MirBinOp::LtEq
            | MirBinOp::Gt
            | MirBinOp::GtEq
            | MirBinOp::And
            | MirBinOp::Or => Some(MirType::Bool),
            MirBinOp::Add
            | MirBinOp::Sub
            | MirBinOp::Mul
            | MirBinOp::Div
            | MirBinOp::Rem
            | MirBinOp::BitAnd
            | MirBinOp::BitOr
            | MirBinOp::BitXor
            | MirBinOp::Shl
            | MirBinOp::Shr => {
                let lt = infer_val_type_with(lhs, record_types, var_types, field_types, strict_literals);
                let rt = infer_val_type_with(rhs, record_types, var_types, field_types, strict_literals);
                match (lt, rt) {
                    (Some(MirType::Int(b1)), Some(MirType::Int(b2))) => Some(MirType::Int(b1.max(b2))),
                    (Some(MirType::Uint(b1)), Some(MirType::Uint(b2))) => Some(MirType::Uint(b1.max(b2))),
                    (Some(a), None) | (None, Some(a)) => Some(a),
                    (Some(a), Some(_)) => Some(a),
                    (None, None) => None,
                }
            }
        },
        MirValue::MapLiteral(_) => None,
    }
}

pub(crate) fn collect_local_vars(func: &MirFunction) -> BTreeSet<String> {
    let mut locals = BTreeSet::new();
    for (name, _, _) in &func.params {
        locals.insert(name.clone());
    }
    for bb in &func.blocks {
        for stmt in &bb.stmts {
            match stmt {
                MirStmt::Assign {
                    target: MirValue::Local(name),
                    ..
                } => {
                    locals.insert(name.clone());
                }
                MirStmt::CheckedBinOp { dst, .. } => {
                    locals.insert(dst.clone());
                }
                _ => {}
            }
        }
    }
    locals
}

pub(crate) fn canonical_field_key(base: &str, field: &str, record_types: &BTreeMap<String, String>) -> u128 {
    let canonical_base = record_types.get(base).map(String::as_str).unwrap_or(base);
    const_hash_key_128(&format!("{canonical_base}.{field}"))
}


fn mir_value_uses_msg_value(val: &MirValue) -> bool {
    match val {
        MirValue::Local(n) => n == "msg_value",
        MirValue::Field { .. }
        | MirValue::Bool(_)
        | MirValue::Int(_)
        | MirValue::Str(_)
        | MirValue::Caller
        | MirValue::Owner => false,
        MirValue::Index { base, index } => {
            mir_value_uses_msg_value(base) || mir_value_uses_msg_value(index)
        }
        MirValue::MapLiteral(entries) => {
            entries.iter().any(|(k, v)| mir_value_uses_msg_value(k) || mir_value_uses_msg_value(v))
        }
        MirValue::ArrayLiteral(elems) => elems.iter().any(mir_value_uses_msg_value),
        MirValue::Not(inner) | MirValue::BitNot { inner, .. } => mir_value_uses_msg_value(inner),
        MirValue::Binary { lhs, rhs, .. } => {
            mir_value_uses_msg_value(lhs) || mir_value_uses_msg_value(rhs)
        }
    }
}

/// Returns `true` if `func` contains a read of `msg_value` on a path where `msg_value` is
/// not definitely shadowed by a parameter or prior local assignment.
fn func_uses_unshadowed_msg_value(func: &MirFunction) -> bool {
    let param_shadowed = func.params.iter().any(|(n, _, _)| n == "msg_value");
    if param_shadowed {
        return false;
    }
    if func.auth_check.as_ref().is_some_and(mir_value_uses_msg_value) {
        return true;
    }
    if func.blocks.is_empty() {
        return false;
    }
    let id_to_idx: BTreeMap<usize, usize> =
        func.blocks.iter().enumerate().map(|(i, bb)| (bb.id, i)).collect();
    let mut preds: Vec<Vec<usize>> = vec![Vec::new(); func.blocks.len()];
    for (i, bb) in func.blocks.iter().enumerate() {
        match bb.terminator {
            MirTerminator::Jump(t) => {
                if let Some(&ti) = id_to_idx.get(&t) {
                    preds[ti].push(i);
                }
            }
            MirTerminator::Branch { then_bb, else_bb, .. } => {
                if let Some(&ti) = id_to_idx.get(&then_bb) {
                    preds[ti].push(i);
                }
                if let Some(&ei) = id_to_idx.get(&else_bb) {
                    preds[ei].push(i);
                }
            }
            MirTerminator::Return(_) | MirTerminator::Revert(_) | MirTerminator::RevertError(_) => {}
        }
    }
    let block_defs: Vec<bool> = func
        .blocks
        .iter()
        .map(|bb| {
            bb.stmts.iter().any(|s| match s {
                MirStmt::Assign { target: MirValue::Local(t), .. } => t == "msg_value",
                MirStmt::CheckedBinOp { dst, .. } => dst == "msg_value",
                _ => false,
            })
        })
        .collect();
    // Standard must-def fixed-point: `in_def[i]` is true iff `msg_value` is assigned on all
    // reachable paths from block 0 to the entry of block `i`.
    let mut in_def = vec![true; func.blocks.len()];
    let mut out_def = vec![true; func.blocks.len()];
    in_def[0] = false;
    out_def[0] = block_defs[0];
    let mut changed = true;
    while changed {
        changed = false;
        for i in 1..func.blocks.len() {
            let next_in = if preds[i].is_empty() {
                false
            } else {
                preds[i].iter().all(|&p| out_def[p])
            };
            let next_out = next_in || block_defs[i];
            if next_in != in_def[i] || next_out != out_def[i] {
                in_def[i] = next_in;
                out_def[i] = next_out;
                changed = true;
            }
        }
    }
    for (i, bb) in func.blocks.iter().enumerate() {
        let mut shadowed = in_def[i];
        for stmt in &bb.stmts {
            let hit = match stmt {
                MirStmt::Require { cond, error, .. } => {
                    !shadowed
                        && (mir_value_uses_msg_value(cond)
                            || error
                                .as_ref()
                                .is_some_and(|e| e.args.iter().any(mir_value_uses_msg_value)))
                }
                MirStmt::Assign { target, value } => {
                    let rhs = !shadowed && mir_value_uses_msg_value(value);
                    let lhs = match target {
                        MirValue::Local(t) if t == "msg_value" => {
                            shadowed = true;
                            false
                        }
                        MirValue::Local(_) => false,
                        other => !shadowed && mir_value_uses_msg_value(other),
                    };
                    rhs || lhs
                }
                MirStmt::CheckedBinOp { dst, lhs, rhs, .. } => {
                    let h = !shadowed
                        && (mir_value_uses_msg_value(lhs) || mir_value_uses_msg_value(rhs));
                    if dst == "msg_value" {
                        shadowed = true;
                    }
                    h
                }
                MirStmt::Transfer { amount, from, to } => {
                    !shadowed
                        && (mir_value_uses_msg_value(amount)
                            || mir_value_uses_msg_value(from)
                            || mir_value_uses_msg_value(to))
                }
                MirStmt::Mint { amount, to } => {
                    !shadowed
                        && (mir_value_uses_msg_value(amount) || mir_value_uses_msg_value(to))
                }
                MirStmt::Burn { amount, from } => {
                    !shadowed
                        && (mir_value_uses_msg_value(amount) || mir_value_uses_msg_value(from))
                }
                MirStmt::Create { .. } => false,
                MirStmt::Destroy { target } => !shadowed && mir_value_uses_msg_value(target),
                MirStmt::ExternalCall { args, .. } | MirStmt::Emit { args, .. } => {
                    !shadowed && args.iter().any(mir_value_uses_msg_value)
                }
            };
            if hit {
                return true;
            }
        }
        let term_hit = match &bb.terminator {
            MirTerminator::Return(Some(v)) => !shadowed && mir_value_uses_msg_value(v),
            MirTerminator::Branch { cond, .. } => !shadowed && mir_value_uses_msg_value(cond),
            MirTerminator::RevertError(err) => {
                !shadowed && err.args.iter().any(mir_value_uses_msg_value)
            }
            MirTerminator::Return(None) | MirTerminator::Jump(_) | MirTerminator::Revert(_) => false,
        };
        if term_hit {
            return true;
        }
    }
    false
}

/// Validates that a `MirModule` does not rely on EVM-only features unsupported on Solana.
///
/// Rejects `[HIGH-6]` `payable` actions and unshadowed `msg_value` reads, since Solana
/// instructions do not carry an attached native value like EVM `CALLVALUE`.
pub fn validate_solana_mir(mir: &MirModule) -> Result<(), String> {
    for func in mir.init.iter().chain(mir.functions.iter()) {
        if func.is_payable {
            return Err(format!(
                "Solana backend does not support `payable action {}`: Solana instructions do not carry attached native value (`msg_value`); use System Program CPI or explicit lamport transfers, or compile with `--target evm`",
                func.name
            ));
        }
        if func_uses_unshadowed_msg_value(func) {
            return Err(format!(
                "Solana backend does not support `msg_value` in `{}`: Solana instructions do not carry attached native value (`CALLVALUE`); use System Program CPI or explicit lamport transfers, or compile with `--target evm`",
                func.name
            ));
        }
        if let Some(interval) = &func.automated_interval {
            validate_solana_int_literals_in_val(interval, &func.name)?;
        }
        if let Some(auth) = &func.auth_check {
            validate_solana_int_literals_in_val(auth, &func.name)?;
        }
        for bb in &func.blocks {
            for stmt in &bb.stmts {
                match stmt {
                    MirStmt::Require { cond, .. } => {
                        validate_solana_int_literals_in_val(cond, &func.name)?;
                    }
                    MirStmt::Assign { target, value } => {
                        validate_solana_int_literals_in_val(target, &func.name)?;
                        validate_solana_int_literals_in_val(value, &func.name)?;
                    }
                    MirStmt::CheckedBinOp { lhs, rhs, .. } => {
                        validate_solana_int_literals_in_val(lhs, &func.name)?;
                        validate_solana_int_literals_in_val(rhs, &func.name)?;
                    }
                    MirStmt::Transfer { amount, from, to } => {
                        validate_solana_int_literals_in_val(amount, &func.name)?;
                        validate_solana_int_literals_in_val(from, &func.name)?;
                        validate_solana_int_literals_in_val(to, &func.name)?;
                    }
                    MirStmt::Mint { amount, to } => {
                        validate_solana_int_literals_in_val(amount, &func.name)?;
                        validate_solana_int_literals_in_val(to, &func.name)?;
                    }
                    MirStmt::Burn { amount, from } => {
                        validate_solana_int_literals_in_val(amount, &func.name)?;
                        validate_solana_int_literals_in_val(from, &func.name)?;
                    }
                    MirStmt::Destroy { target } => {
                        validate_solana_int_literals_in_val(target, &func.name)?;
                    }
                    MirStmt::ExternalCall { args, .. } | MirStmt::Emit { args, .. } => {
                        for arg in args {
                            validate_solana_int_literals_in_val(arg, &func.name)?;
                        }
                    }
                    MirStmt::Create { .. } => {}
                }
            }
            match &bb.terminator {
                MirTerminator::Return(Some(v)) => {
                    validate_solana_int_literals_in_val(v, &func.name)?;
                }
                MirTerminator::Branch { cond, .. } => {
                    validate_solana_int_literals_in_val(cond, &func.name)?;
                }
                _ => {}
            }
        }
    }
    Ok(())
}
