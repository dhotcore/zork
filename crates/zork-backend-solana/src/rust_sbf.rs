//! Zero-dependency no_std Rust SBF crate emitter (MIR -> Rust SBF source).

use std::collections::{BTreeMap, BTreeSet};
use zork_ir::mir::{MirBinOp, MirBlock, MirFunction, MirModule, MirStmt, MirTerminator, MirType, MirValue};

use crate::ir_ll::{resolve_func_pda_checks, ResolvedPdaSeed};
use crate::type_info::{
    all_literal_pda_seeds, build_record_param_map, canonical_field_key, collect_local_vars,
    const_hash_key_128, format_byte_slice_rs, func_has_dynamic_params,
    is_bytes_type,
    param_wire_size, parse_u128_lit, sanitize_ident, signed_bounds,
    validate_solana_mir, FunctionTypeInfo, ModuleTypeInfo,
};

fn emit_rust_key_expr(
    val: &MirValue,
    record_types: &BTreeMap<String, String>,
    locals: &BTreeSet<String>,
    ty_info: Option<&FunctionTypeInfo<'_>>,
) -> String {
    match val {
        MirValue::Field { base, field } => {
            let fkey = canonical_field_key(base, field, record_types);
            if record_types.contains_key(base) && locals.contains(base) {
                let id_var = sanitize_ident(base);
                format!("hash_combine_128(0x{fkey:032x}u128, {id_var})")
            } else {
                format!("hash_combine_128(0x{fkey:032x}u128, 0u128)")
            }
        }
        MirValue::Index { base, index } => {
            let base_key = emit_rust_key_expr(base, record_types, locals, ty_info);
            let idx_expr = emit_rust_value_raw(index, record_types, locals, ty_info);
            format!("hash_combine_128({base_key}, {idx_expr})")
        }
        MirValue::Local(name) => {
            let lkey = const_hash_key_128(&format!("local.{name}"));
            if locals.contains(name) {
                let v = sanitize_ident(name);
                format!("hash_combine_128(0x{lkey:032x}u128, {v})")
            } else {
                format!("0x{lkey:032x}u128")
            }
        }
        MirValue::Caller => "hash_combine_128(0x4341_4c4c_4552_0001_4341_4c4c_4552_0001u128, caller)".into(),
        MirValue::Owner => "OWNER_KEY".into(),
        other => {
            let e = emit_rust_value_raw(other, record_types, locals, ty_info);
            format!("hash_combine_128(0x5641_4c5f_4b45_5901_5641_4c5f_4b45_5901u128, {e})")
        }
    }
}

fn emit_rust_res_key_expr(
    val: &MirValue,
    record_types: &BTreeMap<String, String>,
    locals: &BTreeSet<String>,
) -> String {
    match val {
        MirValue::Local(name) if record_types.contains_key(name) && locals.contains(name) => {
            // Fallback for hand-constructed MIR that passes a bare Record local
            // without going through `lower_contract_to_mir` (which resolves the real field).
            let fkey = canonical_field_key(name, "amount", record_types);
            let id_var = sanitize_ident(name);
            format!("hash_combine_128(0x{fkey:032x}u128, {id_var})")
        }
        _ => emit_rust_key_expr(val, record_types, locals, None),
    }
}

fn emit_rust_value(
    val: &MirValue,
    record_types: &BTreeMap<String, String>,
    locals: &BTreeSet<String>,
    ty_info: &FunctionTypeInfo<'_>,
) -> String {
    emit_rust_value_raw(val, record_types, locals, Some(ty_info))
}

fn emit_rust_pubkey_expr(
    val: &MirValue,
    record_types: &BTreeMap<String, String>,
    locals: &BTreeSet<String>,
    ty_info: &FunctionTypeInfo<'_>,
) -> Option<String> {
    match val {
        MirValue::Caller => Some("*(caller_pk as *const [u8; 32])".into()),
        MirValue::Owner => Some("kv_get_pubkey(data, data_len, OWNER_KEY)".into()),
        MirValue::Local(name) => {
            if locals.contains(name) && matches!(ty_info.var_types.get(name), Some(MirType::Address)) {
                Some(format!("{}_pk", sanitize_ident(name)))
            } else {
                None
            }
        }
        MirValue::Field { .. } | MirValue::Index { .. } if ty_info.is_address_val(val) => {
            let key = emit_rust_key_expr(val, record_types, locals, Some(ty_info));
            Some(format!("kv_get_pubkey(data, data_len, {key})"))
        }
        _ => None,
    }
}

fn emit_rust_bytes_parts(
    val: &MirValue,
    record_types: &BTreeMap<String, String>,
    locals: &BTreeSet<String>,
    ty_info: &FunctionTypeInfo<'_>,
    buf_name: &str,
    len_name: &str,
) -> Option<(String, String, String)> {
    match val {
        MirValue::Str(s) => {
            let bytes = s.as_bytes();
            let slice = format_byte_slice_rs(bytes);
            Some((
                String::new(),
                format!("({slice}).as_ptr()"),
                format!("{}usize", bytes.len()),
            ))
        }
        MirValue::Local(name) => {
            if locals.contains(name) && matches!(ty_info.var_types.get(name), Some(MirType::String | MirType::Bytes)) {
                let ident = sanitize_ident(name);
                Some((
                    String::new(),
                    format!("{ident}_buf.as_ptr()"),
                    format!("{ident}_len"),
                ))
            } else if ty_info.is_bytes_val(val) {
                let key = const_hash_key_128(&format!("local.{name}"));
                let setup = format!(
                    "let mut {buf_name} = [0u8; MAX_BYTES_LEN]; let {len_name} = kv_get_bytes(data, data_len, 0x{key:032x}u128, &mut {buf_name}); "
                );
                Some((setup, format!("{buf_name}.as_ptr()"), len_name.to_string()))
            } else {
                None
            }
        }
        MirValue::Field { .. } | MirValue::Index { .. } if ty_info.is_bytes_val(val) => {
            let key = emit_rust_key_expr(val, record_types, locals, Some(ty_info));
            let setup = format!(
                "let mut {buf_name} = [0u8; MAX_BYTES_LEN]; let {len_name} = kv_get_bytes(data, data_len, {key}, &mut {buf_name}); "
            );
            Some((setup, format!("{buf_name}.as_ptr()"), len_name.to_string()))
        }
        _ => None,
    }
}

fn emit_rust_value_raw(
    val: &MirValue,
    record_types: &BTreeMap<String, String>,
    locals: &BTreeSet<String>,
    ty_info: Option<&FunctionTypeInfo<'_>>,
) -> String {
    match val {
        MirValue::Bool(true) => "1u128".into(),
        MirValue::Bool(false) => "0u128".into(),
        MirValue::Int(s) => format!("{}u128", parse_u128_lit(s)),
        MirValue::Str(s) => format!("0x{:032x}u128", const_hash_key_128(s)),
        MirValue::Caller => "caller".into(),
        MirValue::Owner => "kv_get_pubkey_hash(data, data_len, OWNER_KEY)".into(),
        MirValue::Local(name) => {
            if locals.contains(name) {
                sanitize_ident(name)
            } else if name == "timestamp" {
                "get_clock_timestamp()".into()
            } else {
                let key = const_hash_key_128(&format!("local.{name}"));
                format!("kv_get(data, data_len, 0x{key:032x}u128)")
            }
        }
        MirValue::Field { .. } | MirValue::Index { .. } => {
            let key = emit_rust_key_expr(val, record_types, locals, ty_info);
            if ty_info.is_some_and(|ti| ti.is_address_val(val)) {
                format!("kv_get_pubkey_hash(data, data_len, {key})")
            } else {
                format!("kv_get(data, data_len, {key})")
            }
        }
        MirValue::MapLiteral(_) | MirValue::ArrayLiteral(_) => "0u128".into(),
        MirValue::Not(inner) => {
            let e = emit_rust_value_raw(inner, record_types, locals, ty_info);
            format!("(if ({e}) == 0 {{ 1u128 }} else {{ 0u128 }})")
        }
        MirValue::BitNot { inner, ty } => {
            let e = emit_rust_value_raw(inner, record_types, locals, ty_info);
            if let Some(MirType::Uint(bits) | MirType::Amount { bits, .. }) = ty {
                if *bits > 0 && *bits < 128 {
                    let mask: u128 = (1u128 << *bits) - 1;
                    format!("((!({e})) & {mask}u128)")
                } else {
                    format!("(!({e}))")
                }
            } else {
                format!("(!({e}))")
            }
        }
        MirValue::Binary { op, lhs, rhs } => {
            if let (Some(ti), MirBinOp::Eq | MirBinOp::NotEq) = (ty_info, op) {
                let eq_res = if matches!(op, MirBinOp::Eq) { ("1u128", "0u128") } else { ("0u128", "1u128") };
                if ti.is_bytes_val(lhs) || ti.is_bytes_val(rhs) {
                    if let (Some((ls, lp, ll)), Some((rs, rp, rl))) = (
                        emit_rust_bytes_parts(lhs, record_types, locals, ti, "_lb", "_ll"),
                        emit_rust_bytes_parts(rhs, record_types, locals, ti, "_rb", "_rl"),
                    ) {
                        return format!(
                            "({{ {ls}{rs}if bytes_eq({lp}, {ll}, {rp}, {rl}) {{ {} }} else {{ {} }} }})",
                            eq_res.0, eq_res.1
                        );
                    }
                }
                if let (Some(lpk), Some(rpk)) = (
                    emit_rust_pubkey_expr(lhs, record_types, locals, ti),
                    emit_rust_pubkey_expr(rhs, record_types, locals, ti),
                ) {
                    return format!(
                        "({{ let _lpk = {lpk}; let _rpk = {rpk}; if pubkey_eq(_lpk.as_ptr(), _rpk.as_ptr()) {{ {} }} else {{ {} }} }})",
                        eq_res.0, eq_res.1
                    );
                }
                let is_zero_rhs = matches!(rhs.as_ref(), MirValue::Int(s) if parse_u128_lit(s) == 0);
                let is_zero_lhs = matches!(lhs.as_ref(), MirValue::Int(s) if parse_u128_lit(s) == 0);
                if is_zero_rhs {
                    if let Some(lpk) = emit_rust_pubkey_expr(lhs, record_types, locals, ti) {
                        return format!(
                            "({{ let _pk = {lpk}; if pubkey_is_zero(_pk.as_ptr()) {{ {} }} else {{ {} }} }})",
                            eq_res.0, eq_res.1
                        );
                    }
                }
                if is_zero_lhs {
                    if let Some(rpk) = emit_rust_pubkey_expr(rhs, record_types, locals, ti) {
                        return format!(
                            "({{ let _pk = {rpk}; if pubkey_is_zero(_pk.as_ptr()) {{ {} }} else {{ {} }} }})",
                            eq_res.0, eq_res.1
                        );
                    }
                }
            }
            let l = emit_rust_value_raw(lhs, record_types, locals, ty_info);
            let r = emit_rust_value_raw(rhs, record_types, locals, ty_info);
            let signed = ty_info.is_some_and(|ti| ti.is_signed_val(lhs) || ti.is_signed_val(rhs));
            match op {
                MirBinOp::Add if signed => format!(
                    "match (({l}) as i128).checked_add(({r}) as i128) {{ Some(v) => v as u128, None => return 11 }}"
                ),
                MirBinOp::Add => format!(
                    "match ({l}).checked_add({r}) {{ Some(v) => v, None => return 11 }}"
                ),
                MirBinOp::Sub if signed => format!(
                    "match (({l}) as i128).checked_sub(({r}) as i128) {{ Some(v) => v as u128, None => return 11 }}"
                ),
                MirBinOp::Sub => format!(
                    "match ({l}).checked_sub({r}) {{ Some(v) => v, None => return 11 }}"
                ),
                MirBinOp::Mul if signed => format!(
                    "match (({l}) as i128).checked_mul(({r}) as i128) {{ Some(v) => v as u128, None => return 11 }}"
                ),
                MirBinOp::Mul => format!(
                    "match ({l}).checked_mul({r}) {{ Some(v) => v, None => return 11 }}"
                ),
                MirBinOp::Div if signed => format!(
                    "({{ let _l = ({l}) as i128; let _r = ({r}) as i128; if _r == 0 {{ return 11; }} match _l.checked_div(_r) {{ Some(v) => v as u128, None => return 11 }} }})"
                ),
                MirBinOp::Div => format!("({{ let _r = ({r}); if _r == 0 {{ return 11; }} ({l}) / _r }})"),
                MirBinOp::Rem if signed => format!(
                    "({{ let _l = ({l}) as i128; let _r = ({r}) as i128; if _r == 0 {{ return 11; }} match _l.checked_rem(_r) {{ Some(v) => v as u128, None => return 11 }} }})"
                ),
                MirBinOp::Rem => format!("({{ let _r = ({r}); if _r == 0 {{ return 11; }} ({l}) % _r }})"),
                MirBinOp::Eq => format!("(if ({l}) == ({r}) {{ 1u128 }} else {{ 0u128 }})"),
                MirBinOp::NotEq => format!("(if ({l}) != ({r}) {{ 1u128 }} else {{ 0u128 }})"),
                MirBinOp::Lt if signed => format!("(if (({l}) as i128) < (({r}) as i128) {{ 1u128 }} else {{ 0u128 }})"),
                MirBinOp::Lt => format!("(if ({l}) < ({r}) {{ 1u128 }} else {{ 0u128 }})"),
                MirBinOp::LtEq if signed => format!("(if (({l}) as i128) <= (({r}) as i128) {{ 1u128 }} else {{ 0u128 }})"),
                MirBinOp::LtEq => format!("(if ({l}) <= ({r}) {{ 1u128 }} else {{ 0u128 }})"),
                MirBinOp::Gt if signed => format!("(if (({l}) as i128) > (({r}) as i128) {{ 1u128 }} else {{ 0u128 }})"),
                MirBinOp::Gt => format!("(if ({l}) > ({r}) {{ 1u128 }} else {{ 0u128 }})"),
                MirBinOp::GtEq if signed => format!("(if (({l}) as i128) >= (({r}) as i128) {{ 1u128 }} else {{ 0u128 }})"),
                MirBinOp::GtEq => format!("(if ({l}) >= ({r}) {{ 1u128 }} else {{ 0u128 }})"),
                MirBinOp::And => format!("(if ({l}) != 0 && ({r}) != 0 {{ 1u128 }} else {{ 0u128 }})"),
                MirBinOp::Or => format!("(if ({l}) != 0 || ({r}) != 0 {{ 1u128 }} else {{ 0u128 }})"),
                MirBinOp::BitAnd => format!("(({l}) & ({r}))"),
                MirBinOp::BitOr => format!("(({l}) | ({r}))"),
                MirBinOp::BitXor => format!("(({l}) ^ ({r}))"),
                MirBinOp::Shl => format!("({{ let _l = ({l}); let _r = ({r}); if _r >= 128 {{ 0u128 }} else {{ _l << (_r as u32) }} }})"),
                MirBinOp::Shr => format!("({{ let _l = ({l}); let _r = ({r}); if _r >= 128 {{ 0u128 }} else {{ _l >> (_r as u32) }} }})"),
            }
        }
    }
}

fn emit_rust_stmt(
    out: &mut String,
    stmt: &MirStmt,
    record_types: &BTreeMap<String, String>,
    locals: &BTreeSet<String>,
    ty_info: &FunctionTypeInfo<'_>,
    error_codes: &BTreeMap<String, u64>,
) {
    match stmt {
        MirStmt::Require { cond, error, .. } => {
            let c = emit_rust_value(cond, record_types, locals, ty_info);
            if let Some(err_ref) = error {
                if let Some(&code) = error_codes.get(&err_ref.name) {
                    out.push_str(&format!(
                        "                if ({c}) == 0 {{ sol_log_bytes(b\"{}\"); return {code}; }}\n",
                        err_ref.name
                    ));
                } else {
                    out.push_str(&format!("                if ({c}) == 0 {{ return 10; }}\n"));
                }
            } else {
                out.push_str(&format!("                if ({c}) == 0 {{ return 10; }}\n"));
            }
        }
        MirStmt::Assign { target, value } => {
            if let MirValue::MapLiteral(entries) = value {
                let base_key = emit_rust_key_expr(target, record_types, locals, Some(ty_info));
                out.push_str(&format!("                let _map_base = {base_key};\n"));
                for (k, v) in entries {
                    let ke = emit_rust_value(k, record_types, locals, ty_info);
                    let ve = emit_rust_value(v, record_types, locals, ty_info);
                    out.push_str(&format!(
                        "                {{ let _rc = kv_set(data, data_len, hash_combine_128(_map_base, {ke}), {ve}); if _rc != 0 {{ return _rc; }} }}\n"
                    ));
                }
            } else if let MirValue::Local(name) = target {
                let ident = sanitize_ident(name);
                if locals.contains(name) {
                    if matches!(ty_info.var_types.get(name), Some(MirType::String | MirType::Bytes)) {
                        if let Some((setup, ptr_expr, len_expr)) =
                            emit_rust_bytes_parts(value, record_types, locals, ty_info, "_sb", "_sl")
                        {
                            out.push_str(&format!(
                                "                {{ {setup}let _src_p = {ptr_expr}; let _src_l = {len_expr}; if _src_l > MAX_BYTES_LEN {{ return 9; }} let mut _bi = 0usize; while _bi < _src_l {{ {ident}_buf[_bi] = *_src_p.add(_bi); _bi += 1; }} {ident}_len = _src_l; {ident} = _src_l as u128; }}\n"
                            ));
                        } else {
                            let ve = emit_rust_value(value, record_types, locals, ty_info);
                            out.push_str(&format!("                {ident} = {ve};\n"));
                        }
                    } else if matches!(ty_info.var_types.get(name), Some(MirType::Address)) {
                        if let Some(pk_expr) = emit_rust_pubkey_expr(value, record_types, locals, ty_info) {
                            out.push_str(&format!(
                                "                {ident}_pk = {pk_expr};\n\
                                 \x20               {ident} = hash_pubkey({ident}_pk.as_ptr());\n"
                            ));
                        } else if matches!(value, MirValue::Int(s) if parse_u128_lit(s) == 0) {
                            out.push_str(&format!(
                                "                {ident}_pk = [0u8; 32];\n\
                                 \x20               {ident} = 0u128;\n"
                            ));
                        } else {
                            let ve = emit_rust_value(value, record_types, locals, ty_info);
                            out.push_str(&format!("                {ident} = {ve};\n"));
                        }
                    } else {
                        let ve = emit_rust_value(value, record_types, locals, ty_info);
                        out.push_str(&format!("                {ident} = {ve};\n"));
                    }
                } else {
                    let key = const_hash_key_128(&format!("local.{name}"));
                    if ty_info.is_bytes_val(target) {
                        if let Some((setup, ptr_expr, len_expr)) =
                            emit_rust_bytes_parts(value, record_types, locals, ty_info, "_sb", "_sl")
                        {
                            out.push_str(&format!(
                                "                {{ {setup}let _rc = kv_set_bytes(data, data_len, 0x{key:032x}u128, {ptr_expr}, {len_expr}); if _rc != 0 {{ return _rc; }} }}\n"
                            ));
                        } else {
                            let ve = emit_rust_value(value, record_types, locals, ty_info);
                            out.push_str(&format!(
                                "                {{ let _rc = kv_set(data, data_len, 0x{key:032x}u128, {ve}); if _rc != 0 {{ return _rc; }} }}\n"
                            ));
                        }
                    } else if ty_info.is_address_val(target) {
                        if let Some(pk_expr) = emit_rust_pubkey_expr(value, record_types, locals, ty_info) {
                            out.push_str(&format!(
                                "                {{ let _pk = {pk_expr}; let _rc = kv_set_pubkey(data, data_len, 0x{key:032x}u128, &_pk); if _rc != 0 {{ return _rc; }} }}\n"
                            ));
                        } else if matches!(value, MirValue::Int(s) if parse_u128_lit(s) == 0) {
                            out.push_str(&format!(
                                "                {{ let _pk = [0u8; 32]; let _rc = kv_set_pubkey(data, data_len, 0x{key:032x}u128, &_pk); if _rc != 0 {{ return _rc; }} }}\n"
                            ));
                        } else {
                            let ve = emit_rust_value(value, record_types, locals, ty_info);
                            out.push_str(&format!(
                                "                {{ let _rc = kv_set(data, data_len, 0x{key:032x}u128, {ve}); if _rc != 0 {{ return _rc; }} }}\n"
                            ));
                        }
                    } else {
                        let ve = emit_rust_value(value, record_types, locals, ty_info);
                        out.push_str(&format!(
                            "                {{ let _rc = kv_set(data, data_len, 0x{key:032x}u128, {ve}); if _rc != 0 {{ return _rc; }} }}\n"
                        ));
                    }
                }
            } else {
                let key = emit_rust_key_expr(target, record_types, locals, Some(ty_info));
                if ty_info.is_bytes_val(target) {
                    if let Some((setup, ptr_expr, len_expr)) =
                        emit_rust_bytes_parts(value, record_types, locals, ty_info, "_sb", "_sl")
                    {
                        out.push_str(&format!(
                            "                {{ {setup}let _rc = kv_set_bytes(data, data_len, {key}, {ptr_expr}, {len_expr}); if _rc != 0 {{ return _rc; }} }}\n"
                        ));
                    } else {
                        let ve = emit_rust_value(value, record_types, locals, ty_info);
                        out.push_str(&format!(
                            "                {{ let _rc = kv_set(data, data_len, {key}, {ve}); if _rc != 0 {{ return _rc; }} }}\n"
                        ));
                    }
                } else if ty_info.is_address_val(target) {
                    if let Some(pk_expr) = emit_rust_pubkey_expr(value, record_types, locals, ty_info) {
                        out.push_str(&format!(
                            "                {{ let _pk = {pk_expr}; let _rc = kv_set_pubkey(data, data_len, {key}, &_pk); if _rc != 0 {{ return _rc; }} }}\n"
                        ));
                    } else if matches!(value, MirValue::Int(s) if parse_u128_lit(s) == 0) {
                        out.push_str(&format!(
                            "                {{ let _pk = [0u8; 32]; let _rc = kv_set_pubkey(data, data_len, {key}, &_pk); if _rc != 0 {{ return _rc; }} }}\n"
                        ));
                    } else {
                        let ve = emit_rust_value(value, record_types, locals, ty_info);
                        out.push_str(&format!(
                            "                {{ let _rc = kv_set(data, data_len, {key}, {ve}); if _rc != 0 {{ return _rc; }} }}\n"
                        ));
                    }
                } else {
                    let ve = emit_rust_value(value, record_types, locals, ty_info);
                    out.push_str(&format!(
                        "                {{ let _rc = kv_set(data, data_len, {key}, {ve}); if _rc != 0 {{ return _rc; }} }}\n"
                    ));
                }
            }
        }
        MirStmt::CheckedBinOp { dst, op, lhs, rhs, ty } => {
            let ident = sanitize_ident(dst);
            let l = emit_rust_value(lhs, record_types, locals, ty_info);
            let r = emit_rust_value(rhs, record_types, locals, ty_info);
            let is_signed_arith = matches!(ty, MirType::Int(_));
            let is_signed_cmp = matches!(
                op,
                MirBinOp::Lt | MirBinOp::LtEq | MirBinOp::Gt | MirBinOp::GtEq
            ) && (ty_info.is_signed_val(lhs) || ty_info.is_signed_val(rhs));

            let expr = if is_signed_arith && matches!(op, MirBinOp::Add | MirBinOp::Sub | MirBinOp::Mul | MirBinOp::Div | MirBinOp::Rem) {
                let inner = match op {
                    MirBinOp::Add => format!("match (({l}) as i128).checked_add(({r}) as i128) {{ Some(v) => v, None => return 11 }}"),
                    MirBinOp::Sub => format!("match (({l}) as i128).checked_sub(({r}) as i128) {{ Some(v) => v, None => return 11 }}"),
                    MirBinOp::Mul => format!("match (({l}) as i128).checked_mul(({r}) as i128) {{ Some(v) => v, None => return 11 }}"),
                    MirBinOp::Div => format!("match (({l}) as i128).checked_div(({r}) as i128) {{ Some(v) => v, None => return 11 }}"),
                    MirBinOp::Rem => format!("match (({l}) as i128).checked_rem(({r}) as i128) {{ Some(v) => v, None => return 11 }}"),
                    _ => unreachable!(),
                };
                if let MirType::Int(bits) = ty {
                    if *bits > 0 && *bits < 128 {
                        let (min_v, max_v) = signed_bounds(*bits);
                        format!("{{ let _sv = {inner}; if _sv < {min_v}i128 || _sv > {max_v}i128 {{ return 11; }} _sv as u128 }}")
                    } else {
                        format!("({inner}) as u128")
                    }
                } else {
                    format!("({inner}) as u128")
                }
            } else {
                match op {
                    MirBinOp::Add | MirBinOp::Sub | MirBinOp::Mul | MirBinOp::Div | MirBinOp::Rem => {
                        let inner = match op {
                            MirBinOp::Add => format!("match ({l}).checked_add({r}) {{ Some(v) => v, None => return 11 }}"),
                            MirBinOp::Sub => format!("match ({l}).checked_sub({r}) {{ Some(v) => v, None => return 11 }}"),
                            MirBinOp::Mul => format!("match ({l}).checked_mul({r}) {{ Some(v) => v, None => return 11 }}"),
                            MirBinOp::Div => format!("match ({l}).checked_div({r}) {{ Some(v) => v, None => return 11 }}"),
                            MirBinOp::Rem => format!("match ({l}).checked_rem({r}) {{ Some(v) => v, None => return 11 }}"),
                            _ => unreachable!(),
                        };
                        match ty {
                            MirType::Uint(bits) | MirType::Amount { bits, .. } if *bits > 0 && *bits < 128 => {
                                format!("{{ let _uv = {inner}; if (_uv >> {bits}) != 0 {{ return 11; }} _uv }}")
                            }
                            _ => inner,
                        }
                    }
                    MirBinOp::Eq | MirBinOp::NotEq => {
                        let eq_res = if matches!(op, MirBinOp::Eq) { ("1u128", "0u128") } else { ("0u128", "1u128") };
                        let is_zero_rhs = matches!(rhs, MirValue::Int(s) if parse_u128_lit(s) == 0);
                        let is_zero_lhs = matches!(lhs, MirValue::Int(s) if parse_u128_lit(s) == 0);
                        if ty_info.is_bytes_val(lhs) || ty_info.is_bytes_val(rhs) {
                            if let (Some((ls, lp, ll)), Some((rs, rp, rl))) = (
                                emit_rust_bytes_parts(lhs, record_types, locals, ty_info, "_lb", "_ll"),
                                emit_rust_bytes_parts(rhs, record_types, locals, ty_info, "_rb", "_rl"),
                            ) {
                                if ls.is_empty() && rs.is_empty() {
                                    format!(
                                        "if bytes_eq({lp}, {ll}, {rp}, {rl}) {{ {} }} else {{ {} }}",
                                        eq_res.0, eq_res.1
                                    )
                                } else {
                                    format!(
                                        "{{ {ls}{rs}if bytes_eq({lp}, {ll}, {rp}, {rl}) {{ {} }} else {{ {} }} }}",
                                        eq_res.0, eq_res.1
                                    )
                                }
                            } else if matches!(op, MirBinOp::Eq) {
                                format!("if ({l}) == ({r}) {{ 1u128 }} else {{ 0u128 }}")
                            } else {
                                format!("if ({l}) != ({r}) {{ 1u128 }} else {{ 0u128 }}")
                            }
                        } else if let (Some(lpk), Some(rpk)) = (
                            emit_rust_pubkey_expr(lhs, record_types, locals, ty_info),
                            emit_rust_pubkey_expr(rhs, record_types, locals, ty_info),
                        ) {
                            format!(
                                "{{ let _lpk = {lpk}; let _rpk = {rpk}; if pubkey_eq(_lpk.as_ptr(), _rpk.as_ptr()) {{ {} }} else {{ {} }} }}",
                                eq_res.0, eq_res.1
                            )
                        } else if is_zero_rhs {
                            if let Some(lpk) = emit_rust_pubkey_expr(lhs, record_types, locals, ty_info) {
                                format!(
                                    "{{ let _pk = {lpk}; if pubkey_is_zero(_pk.as_ptr()) {{ {} }} else {{ {} }} }}",
                                    eq_res.0, eq_res.1
                                )
                            } else if matches!(op, MirBinOp::Eq) {
                                format!("if ({l}) == ({r}) {{ 1u128 }} else {{ 0u128 }}")
                            } else {
                                format!("if ({l}) != ({r}) {{ 1u128 }} else {{ 0u128 }}")
                            }
                        } else if is_zero_lhs {
                            if let Some(rpk) = emit_rust_pubkey_expr(rhs, record_types, locals, ty_info) {
                                format!(
                                    "{{ let _pk = {rpk}; if pubkey_is_zero(_pk.as_ptr()) {{ {} }} else {{ {} }} }}",
                                    eq_res.0, eq_res.1
                                )
                            } else if matches!(op, MirBinOp::Eq) {
                                format!("if ({l}) == ({r}) {{ 1u128 }} else {{ 0u128 }}")
                            } else {
                                format!("if ({l}) != ({r}) {{ 1u128 }} else {{ 0u128 }}")
                            }
                        } else if matches!(op, MirBinOp::Eq) {
                            format!("if ({l}) == ({r}) {{ 1u128 }} else {{ 0u128 }}")
                        } else {
                            format!("if ({l}) != ({r}) {{ 1u128 }} else {{ 0u128 }}")
                        }
                    }
                    MirBinOp::Lt if is_signed_cmp => format!("if (({l}) as i128) < (({r}) as i128) {{ 1u128 }} else {{ 0u128 }}"),
                    MirBinOp::Lt => format!("if ({l}) < ({r}) {{ 1u128 }} else {{ 0u128 }}"),
                    MirBinOp::LtEq if is_signed_cmp => format!("if (({l}) as i128) <= (({r}) as i128) {{ 1u128 }} else {{ 0u128 }}"),
                    MirBinOp::LtEq => format!("if ({l}) <= ({r}) {{ 1u128 }} else {{ 0u128 }}"),
                    MirBinOp::Gt if is_signed_cmp => format!("if (({l}) as i128) > (({r}) as i128) {{ 1u128 }} else {{ 0u128 }}"),
                    MirBinOp::Gt => format!("if ({l}) > ({r}) {{ 1u128 }} else {{ 0u128 }}"),
                    MirBinOp::GtEq if is_signed_cmp => format!("if (({l}) as i128) >= (({r}) as i128) {{ 1u128 }} else {{ 0u128 }}"),
                    MirBinOp::GtEq => format!("if ({l}) >= ({r}) {{ 1u128 }} else {{ 0u128 }}"),
                    MirBinOp::And => format!("if ({l}) != 0 && ({r}) != 0 {{ 1u128 }} else {{ 0u128 }}"),
                    MirBinOp::Or => format!("if ({l}) != 0 || ({r}) != 0 {{ 1u128 }} else {{ 0u128 }}"),
                    MirBinOp::BitAnd => format!("({l}) & ({r})"),
                    MirBinOp::BitOr => format!("({l}) | ({r})"),
                    MirBinOp::BitXor => format!("({l}) ^ ({r})"),
                    MirBinOp::Shl => format!("{{ let _l = ({l}); let _r = ({r}); if _r >= 128 {{ 0u128 }} else {{ _l << (_r as u32) }} }}"),
                    MirBinOp::Shr => format!("{{ let _l = ({l}); let _r = ({r}); if _r >= 128 {{ 0u128 }} else {{ _l >> (_r as u32) }} }}"),
                }
            };
            out.push_str(&format!("                {ident} = {expr};\n"));
        }
        MirStmt::Transfer { amount, from, to } => {
            let amt = emit_rust_value(amount, record_types, locals, ty_info);
            let fkey = emit_rust_res_key_expr(from, record_types, locals);
            let tkey = emit_rust_res_key_expr(to, record_types, locals);
            let bits_opt = ty_info
                .resource_op_bits(to, amount)
                .or_else(|| ty_info.resource_op_bits(from, amount));
            out.push_str("                {\n");
            out.push_str(&format!("                    let _amt = {amt};\n"));
            out.push_str(&format!("                    let _fk = {fkey};\n"));
            out.push_str(&format!("                    let _tk = {tkey};\n"));
            out.push_str("                    let _fb = kv_get(data, data_len, _fk);\n");
            out.push_str("                    let _nfb = match _fb.checked_sub(_amt) { Some(v) => v, None => return 11 };\n");
            out.push_str("                    if _fk != _tk {\n");
            out.push_str("                        let _tb = kv_get(data, data_len, _tk);\n");
            out.push_str("                        let _ntb = match _tb.checked_add(_amt) { Some(v) => v, None => return 11 };\n");
            if let Some(bits) = bits_opt {
                out.push_str(&format!("                        if (_ntb >> {bits}) != 0 {{ return 11; }}\n"));
            }
            out.push_str("                        let _rc1 = kv_set(data, data_len, _fk, _nfb); if _rc1 != 0 { return _rc1; }\n");
            out.push_str("                        let _rc2 = kv_set(data, data_len, _tk, _ntb); if _rc2 != 0 { return _rc2; }\n");
            out.push_str("                    }\n");
            out.push_str("                }\n");
        }
        MirStmt::Mint { amount, to } => {
            let amt = emit_rust_value(amount, record_types, locals, ty_info);
            let tkey = emit_rust_res_key_expr(to, record_types, locals);
            let bits_opt = ty_info.resource_op_bits(to, amount);
            out.push_str("                {\n");
            out.push_str(&format!("                    let _amt = {amt};\n"));
            out.push_str(&format!("                    let _tk = {tkey};\n"));
            out.push_str("                    let _tb = kv_get(data, data_len, _tk);\n");
            out.push_str("                    let _ntb = match _tb.checked_add(_amt) { Some(v) => v, None => return 11 };\n");
            if let Some(bits) = bits_opt {
                out.push_str(&format!("                    if (_ntb >> {bits}) != 0 {{ return 11; }}\n"));
            }
            out.push_str("                    let _rc = kv_set(data, data_len, _tk, _ntb); if _rc != 0 { return _rc; }\n");
            out.push_str("                }\n");
        }
        MirStmt::Burn { amount, from } => {
            let amt = emit_rust_value(amount, record_types, locals, ty_info);
            let fkey = emit_rust_res_key_expr(from, record_types, locals);
            out.push_str("                {\n");
            out.push_str(&format!("                    let _amt = {amt};\n"));
            out.push_str(&format!("                    let _fk = {fkey};\n"));
            out.push_str("                    let _fb = kv_get(data, data_len, _fk);\n");
            out.push_str("                    let _nfb = match _fb.checked_sub(_amt) { Some(v) => v, None => return 11 };\n");
            out.push_str("                    let _rc = kv_set(data, data_len, _fk, _nfb); if _rc != 0 { return _rc; }\n");
            out.push_str("                }\n");
        }
        MirStmt::Create { type_name } => {
            let ckey = const_hash_key_128(&format!("__count.{type_name}"));
            out.push_str(&format!(
                "                {{ let _c = match kv_get(data, data_len, 0x{ckey:032x}u128).checked_add(1) {{ Some(v) => v, None => return 11 }}; let _rc = kv_set(data, data_len, 0x{ckey:032x}u128, _c); if _rc != 0 {{ return _rc; }} }}\n"
            ));
        }
        MirStmt::Destroy { target } => {
            if let MirValue::Local(name) = target {
                if let Some(rec_type) = record_types.get(name) {
                    let dkey = const_hash_key_128(&format!("__destroyed.{rec_type}"));
                    let id_var = sanitize_ident(name);
                    out.push_str(&format!(
                        "                {{ let _dk = hash_combine_128(0x{dkey:032x}u128, {id_var}); if kv_get(data, data_len, _dk) != 0 {{ return 12; }} let _rc = kv_set(data, data_len, _dk, 1u128); if _rc != 0 {{ return _rc; }} }}\n"
                    ));
                    return;
                }
            }
            let tkey = emit_rust_key_expr(target, record_types, locals, Some(ty_info));
            let dkey = const_hash_key_128("__destroyed.field");
            out.push_str(&format!(
                "                {{ let _tk = {tkey}; let _dk = hash_combine_128(0x{dkey:032x}u128, _tk); if kv_get(data, data_len, _dk) != 0 {{ return 12; }} let _rc1 = kv_set(data, data_len, _dk, 1u128); if _rc1 != 0 {{ return _rc1; }} let _rc2 = kv_set(data, data_len, _tk, 0u128); if _rc2 != 0 {{ return _rc2; }} }}\n"
            ));
        }
        MirStmt::Emit { event_name, args } => {
            out.push_str(&format!("                sol_log_bytes(b\"{event_name}\");\n"));
            for (ai, arg) in args.iter().enumerate() {
                if let Some((setup, ptr_expr, len_expr)) = emit_rust_bytes_parts(
                    arg,
                    record_types,
                    locals,
                    ty_info,
                    &format!("_emit_buf_{ai}"),
                    &format!("_emit_len_{ai}"),
                ) {
                    out.push_str(&format!(
                        "                {{ {setup}sol_log_bytes(core::slice::from_raw_parts({ptr_expr}, {len_expr})); }}\n"
                    ));
                } else {
                    let arg_expr = emit_rust_value(arg, record_types, locals, ty_info);
                    out.push_str(&format!("                sol_log_u128({arg_expr});\n"));
                }
            }
        }
        MirStmt::ExternalCall { target, args, .. } => {
            let lower_args: Vec<String> = args
                .iter()
                .map(|a| emit_rust_value(a, record_types, locals, ty_info))
                .collect();
            let t = target.as_str();
            if t == "external_hook" {
                out.push_str("                sol_log_bytes(b\"external_hook\");\n");
            } else if t == "system_create_account" || t == "SystemProgram::create_account" {
                let lamports = lower_args.first().map(String::as_str).unwrap_or("0u128");
                let space = lower_args.get(1).map(String::as_str).unwrap_or("0u128");
                if let Some(owner_idx) = lower_args.get(2) {
                    out.push_str(&format!(
                        "                {{ let _lam = {lamports}; if _lam > (u64::MAX as u128) {{ return 11; }} let _sp = {space}; if _sp > (u64::MAX as u128) {{ return 11; }} let _oi = ({owner_idx}) as usize; if _oi >= num_accounts {{ return 1; }} let _cpi_rc = sol_system_create_account(acct_infos, num_accounts, _lam as u64, _sp as u64, (*acct_infos.add(_oi)).key, program_id); if _cpi_rc != 0 {{ return _cpi_rc; }} }}\n"
                    ));
                } else {
                    out.push_str(&format!(
                        "                {{ let _lam = {lamports}; if _lam > (u64::MAX as u128) {{ return 11; }} let _sp = {space}; if _sp > (u64::MAX as u128) {{ return 11; }} let _cpi_rc = sol_system_create_account(acct_infos, num_accounts, _lam as u64, _sp as u64, program_id, program_id); if _cpi_rc != 0 {{ return _cpi_rc; }} }}\n"
                    ));
                }
            } else if t == "spl_initialize_mint" || t == "SplToken::initialize_mint" {
                let decimals = lower_args.first().map(String::as_str).unwrap_or("0u128");
                out.push_str(&format!(
                    "                {{ let _dec = {decimals}; if _dec > (u8::MAX as u128) {{ return 11; }} let _mint_auth = if num_accounts >= 4 {{ (*acct_infos.add(3)).key as *const u8 }} else {{ program_id }}; let _cpi_rc = sol_spl_initialize_mint(acct_infos, num_accounts, _dec as u8, _mint_auth); if _cpi_rc != 0 {{ return _cpi_rc; }} }}\n"
                ));
            } else if t == "spl_mint_to" || t == "SplToken::mint_to" {
                let amount = lower_args.first().map(String::as_str).unwrap_or("0u128");
                out.push_str(&format!(
                    "                {{ let _amt = {amount}; if _amt > (u64::MAX as u128) {{ return 11; }} let _cpi_rc = sol_spl_mint_to(acct_infos, num_accounts, _amt as u64, program_id); if _cpi_rc != 0 {{ return _cpi_rc; }} }}\n"
                ));
            } else if t == "spl_transfer" || t == "SplToken::transfer" {
                let amount = lower_args.first().map(String::as_str).unwrap_or("0u128");
                out.push_str(&format!(
                    "                {{ let _amt = {amount}; if _amt > (u64::MAX as u128) {{ return 11; }} let _cpi_rc = sol_spl_transfer(acct_infos, num_accounts, _amt as u64, program_id); if _cpi_rc != 0 {{ return _cpi_rc; }} }}\n"
                ));
            } else if t == "spl_burn" || t == "SplToken::burn" {
                let amount = lower_args.first().map(String::as_str).unwrap_or("0u128");
                out.push_str(&format!(
                    "                {{ let _amt = {amount}; if _amt > (u64::MAX as u128) {{ return 11; }} let _cpi_rc = sol_spl_burn(acct_infos, num_accounts, _amt as u64, program_id); if _cpi_rc != 0 {{ return _cpi_rc; }} }}\n"
                ));
            } else if t == "require_owner" || t == "check_owner" {
                let acct_idx = lower_args.first().map(String::as_str).unwrap_or("2u128");
                let prog_idx = lower_args.get(1).map(String::as_str).unwrap_or("1u128");
                out.push_str(&format!(
                    "                {{ let _ai = ({acct_idx}) as usize; let _pi = ({prog_idx}) as usize; if _ai >= num_accounts || _pi >= num_accounts {{ return 1; }} if !pubkey_eq((*acct_infos.add(_ai)).owner, (*acct_infos.add(_pi)).key) {{ return 8; }} }}\n"
                ));
            } else {
                // Real cross-program invocation via sol_invoke_signed_c:
                // args[0] = target instruction discriminant (u8),
                // args[1..] = Address args as 32 raw pubkey bytes, others as 16-byte LE u128.
                let extra_args: Vec<(&MirValue, &String)> = args.iter().zip(lower_args.iter()).skip(1).take(15).collect();
                let mut ix_len: usize = 1;
                let mut resolved_extra: Vec<(Option<String>, &String, usize)> = Vec::with_capacity(extra_args.len());
                for (mval, expr) in &extra_args {
                    let pk_opt = if ty_info.is_address_val(mval) {
                        emit_rust_pubkey_expr(mval, record_types, locals, ty_info)
                    } else {
                        None
                    };
                    let sz = if pk_opt.is_some() { 32 } else { 16 };
                    ix_len += sz;
                    resolved_extra.push((pk_opt, expr, sz));
                }
                out.push_str(&format!(
                    "                // CPI: {target} via sol_invoke_signed_c\n\
                     \x20               {{\n\
                     \x20                   let mut _cpi_ix = [0u8; {ix_len}];\n"
                ));
                if let Some(disc_expr) = lower_args.first() {
                    out.push_str(&format!(
                        "                    _cpi_ix[0] = ({disc_expr}) as u8;\n"
                    ));
                }
                let mut off: usize = 1;
                for (i, (pk_opt, arg_expr, sz)) in resolved_extra.iter().enumerate() {
                    if let Some(pk_expr) = pk_opt {
                        out.push_str(&format!(
                            "                    let _ab{i} = {pk_expr};\n\
                             \x20                   let mut _ai{i} = 0usize;\n\
                             \x20                   while _ai{i} < 32 {{ _cpi_ix[{off} + _ai{i}] = _ab{i}[_ai{i}]; _ai{i} += 1; }}\n"
                        ));
                    } else {
                        out.push_str(&format!(
                            "                    let _ab{i} = ({arg_expr}).to_le_bytes();\n\
                             \x20                   let mut _ai{i} = 0usize;\n\
                             \x20                   while _ai{i} < 16 {{ _cpi_ix[{off} + _ai{i}] = _ab{i}[_ai{i}]; _ai{i} += 1; }}\n"
                        ));
                    }
                    off += *sz;
                }
                out.push_str(&format!(
                    "                    let _cpi_rc = cpi_invoke_zork(acct_infos, num_accounts, program_id, _cpi_ix.as_ptr(), {ix_len});\n\
                     \x20                   if _cpi_rc != 0 {{ return _cpi_rc; }}\n\
                     \x20               }}\n"
                ));
            }
        }
    }
}

fn emit_rust_function(
    out: &mut String,
    fn_sym: &str,
    func: &MirFunction,
    is_init: bool,
    requires_init: bool,
    mod_info: &ModuleTypeInfo,
    pda_checks: &[(usize, String, Vec<ResolvedPdaSeed>)],
) {
    let record_types = build_record_param_map(func);
    let locals = collect_local_vars(func);
    let ty_info = FunctionTypeInfo::from_func(func, &record_types, &mod_info.field_types);

    out.push_str(&format!(
        "#[allow(unused_variables, unused_mut, unused_assignments, dead_code, unused_parens)]\n\
         unsafe fn {fn_sym}(\n\
         \x20   data: *mut u8,\n\
         \x20   data_len: usize,\n\
         \x20   ix_data: *const u8,\n\
         \x20   ix_len: usize,\n\
         \x20   caller: u128,\n\
         \x20   caller_pk: *const u8,\n\
         \x20   has_signer: bool,\n\
         \x20   signers: &[[u8; 32]; MAX_ACCOUNTS],\n\
         \x20   num_signers: usize,\n\
         \x20   num_accounts: usize,\n\
         \x20   program_id: *const u8,\n\
         \x20   acct_infos: *const SolAccountInfoC,\n\
         ) -> u64 {{\n"
    ));

    // Verify minimum account count before binding record parameters from acct_infos.
    // If the first record param is a PDA (has `seed [...]`), it IS the KV state account at acct_infos[0]
    // so record params map to acct_infos[rec_idx]. Otherwise acct_infos[0] is reserved for the shared
    // KV state buffer, so record params map to acct_infos[1 + rec_idx] consistently across all functions.
    let first_rec_is_pda = func
        .params
        .iter()
        .find_map(|(_, ty, _)| match ty {
            MirType::Record(r) => Some(mod_info.seeded_records.contains(r)),
            _ => None,
        })
        .unwrap_or(false);
    let rec_base: usize = if first_rec_is_pda { 0 } else { 1 };
    let min_accounts = func
        .params
        .iter()
        .filter_map(|(_, ty, _)| match ty {
            MirType::Record(r) => Some(r),
            _ => None,
        })
        .enumerate()
        .filter(|(_, r)| !mod_info.singleton_records.contains(*r))
        .map(|(rec_idx, _)| rec_base + rec_idx + 1)
        .max()
        .unwrap_or(0);
    if min_accounts > 0 {
        out.push_str(&format!(
            "    if num_accounts < {min_accounts} {{ return 1; }}\n"
        ));
    }

    // Strict instruction length bounds check (no silent zero-padding on truncated ix_data)
    // Wire ABI: discriminant (1 byte), then non-record params:
    //   Record = 0 bytes (passed in accounts[]; singleton -> 0u128, non-singleton -> hash_pubkey(acct_infos[rec_base + rec_idx].key))
    //   Address = 32 bytes raw pubkey
    //   String / Bytes = Borsh u32 LE length + raw bytes (max MAX_BYTES_LEN)
    //   scalars = 16 bytes LE u128
    let param_names: BTreeSet<String> = func.params.iter().map(|(n, _, _)| n.clone()).collect();
    if func_has_dynamic_params(func) {
        out.push_str("    let mut _ix_off: usize = 1;\n");
        out.push_str("    if ix_len < 1 { return 9; }\n");
        let mut rec_idx: usize = 0;
        for (name, pty, _) in &func.params {
            let ident = sanitize_ident(name);
            match pty {
                MirType::Record(rec_name) => {
                    if mod_info.singleton_records.contains(rec_name) {
                        out.push_str(&format!("    let mut {ident}: u128 = 0;\n"));
                    } else {
                        let acct_slot = rec_base + rec_idx;
                        out.push_str(&format!(
                            "    let mut {ident}: u128 = hash_pubkey((*acct_infos.add({acct_slot})).key);\n"
                        ));
                    }
                    rec_idx += 1;
                }
                MirType::Address => {
                    out.push_str(&format!(
                        "    let _arg_end = match _ix_off.checked_add(32) {{ Some(v) if v <= ix_len => v, _ => return 9 }};\n\
                         \x20   let mut {ident}_pk: [u8; 32] = read_arg_pubkey(ix_data, ix_len, _ix_off);\n\
                         \x20   let mut {ident}: u128 = hash_pubkey({ident}_pk.as_ptr());\n\
                         \x20   _ix_off = _arg_end;\n"
                    ));
                    if is_init {
                        out.push_str(&format!("    if pubkey_is_zero({ident}_pk.as_ptr()) {{ return 17; }}\n"));
                    }
                }
                MirType::String | MirType::Bytes => {
                    out.push_str(&format!(
                        "    let mut {ident}_buf: [u8; MAX_BYTES_LEN] = [0u8; MAX_BYTES_LEN];\n\
                         \x20   let mut {ident}_len: usize = match read_arg_bytes(ix_data, ix_len, &mut _ix_off, &mut {ident}_buf) {{ Ok(n) => n, Err(e) => return e }};\n\
                         \x20   let mut {ident}: u128 = {ident}_len as u128;\n"
                    ));
                }
                _ => {
                    out.push_str(&format!(
                        "    let _arg_end = match _ix_off.checked_add(16) {{ Some(v) if v <= ix_len => v, _ => return 9 }};\n\
                         \x20   let mut {ident}: u128 = read_arg_u128_at(ix_data, ix_len, _ix_off);\n\
                         \x20   _ix_off = _arg_end;\n"
                    ));
                    match pty {
                        MirType::Bool => {
                            out.push_str(&format!("    if {ident} > 1 {{ return 9; }}\n"));
                        }
                        MirType::Uint(bits) | MirType::Amount { bits, .. } if *bits > 0 && *bits < 128 => {
                            out.push_str(&format!("    if ({ident} >> {bits}) != 0 {{ return 9; }}\n"));
                        }
                        MirType::Int(bits) if *bits > 0 && *bits < 128 => {
                            let (min_v, max_v) = signed_bounds(*bits);
                            out.push_str(&format!(
                                "    if ({ident} as i128) < {min_v}i128 || ({ident} as i128) > {max_v}i128 {{ return 9; }}\n"
                            ));
                        }
                        _ => {}
                    }
                }
            }
        }
    } else {
        let min_ix_len: usize = 1 + func.params.iter().map(|(_, ty, _)| param_wire_size(ty)).sum::<usize>();
        out.push_str(&format!("    if ix_len < {min_ix_len} {{ return 9; }}\n"));

        // Bind record parameters from accounts[] (singleton -> 0u128, non-singleton -> hash_pubkey)
        // and non-record parameters from instruction_data[1..] before auth checks.
        let mut param_off: usize = 1;
        let mut rec_idx: usize = 0;
        for (name, pty, _) in &func.params {
            let ident = sanitize_ident(name);
            if let MirType::Record(rec_name) = pty {
                if mod_info.singleton_records.contains(rec_name) {
                    out.push_str(&format!("    let mut {ident}: u128 = 0;\n"));
                } else {
                    let acct_slot = rec_base + rec_idx;
                    out.push_str(&format!(
                        "    let mut {ident}: u128 = hash_pubkey((*acct_infos.add({acct_slot})).key);\n"
                    ));
                }
                rec_idx += 1;
            } else if matches!(pty, MirType::Address) {
                out.push_str(&format!(
                    "    let mut {ident}_pk: [u8; 32] = read_arg_pubkey(ix_data, ix_len, {param_off});\n\
                     \x20   let mut {ident}: u128 = hash_pubkey({ident}_pk.as_ptr());\n"
                ));
                if is_init {
                    out.push_str(&format!("    if pubkey_is_zero({ident}_pk.as_ptr()) {{ return 17; }}\n"));
                }
            } else {
                out.push_str(&format!(
                    "    let mut {ident}: u128 = read_arg_u128_at(ix_data, ix_len, {param_off});\n"
                ));
                match pty {
                    MirType::Bool => {
                        out.push_str(&format!("    if {ident} > 1 {{ return 9; }}\n"));
                    }
                    MirType::Uint(bits) | MirType::Amount { bits, .. } if *bits > 0 && *bits < 128 => {
                        out.push_str(&format!("    if ({ident} >> {bits}) != 0 {{ return 9; }}\n"));
                    }
                    MirType::Int(bits) if *bits > 0 && *bits < 128 => {
                        let (min_v, max_v) = signed_bounds(*bits);
                        out.push_str(&format!(
                            "    if ({ident} as i128) < {min_v}i128 || ({ident} as i128) > {max_v}i128 {{ return 9; }}\n"
                        ));
                    }
                    _ => {}
                }
            }
            param_off += param_wire_size(pty);
        }
    }

    // Runtime multi-PDA & dynamic seed validation via sol_try_find_program_address
    if !pda_checks.is_empty() {
        out.push_str("    // PDA seed validation via sol_try_find_program_address\n");
        out.push_str("    {\n");
        out.push_str("        let mut _derived_pda = [0u8; 32];\n");
        out.push_str("        let mut _pda_bump = 0u8;\n");
        for (ci, (acct_idx, rec_name, seeds)) in pda_checks.iter().enumerate() {
            out.push_str(&format!("        // PDA entity '{rec_name}' at account[{acct_idx}]\n"));
            for (si, s) in seeds.iter().enumerate() {
                match s {
                    ResolvedPdaSeed::Literal(bytes) => {
                        out.push_str(&format!(
                            "        let _seed_{ci}_{si}: &[u8] = {};\n",
                            format_byte_slice_rs(bytes)
                        ));
                    }
                    ResolvedPdaSeed::Param(pn, byte_len) => {
                        let ident = sanitize_ident(pn);
                        if *byte_len == 32 {
                            out.push_str(&format!(
                                "        let _seed_{ci}_{si}: &[u8] = &{ident}_pk[..];\n"
                            ));
                        } else {
                            out.push_str(&format!(
                                "        let _seed_buf_{ci}_{si} = {ident}.to_le_bytes();\n\
                                 \x20       let _seed_{ci}_{si}: &[u8] = &_seed_buf_{ci}_{si}[..{byte_len}];\n"
                            ));
                        }
                    }
                    ResolvedPdaSeed::Caller => {
                        out.push_str(&format!(
                            "        if caller_pk.is_null() {{ return 13; }}\n\
                             \x20       let _seed_{ci}_{si}: &[u8] = core::slice::from_raw_parts(caller_pk, 32);\n"
                        ));
                    }
                }
            }
            let seed_entries: Vec<String> = (0..seeds.len())
                .map(|si| {
                    format!(
                        "SolSignerSeedC {{ addr: _seed_{ci}_{si}.as_ptr(), len: _seed_{ci}_{si}.len() as u64 }}"
                    )
                })
                .collect();
            out.push_str(&format!(
                "        if num_accounts <= {acct_idx} {{ return 1; }}\n\
                 \x20       let _pda_seeds_{ci}: [SolSignerSeedC; {}] = [{}];\n\
                 \x20       let _pda_rc_{ci} = sol_try_find_program_address_raw(_pda_seeds_{ci}.as_ptr(), {}u64, program_id, _derived_pda.as_mut_ptr(), &mut _pda_bump);\n\
                 \x20       if _pda_rc_{ci} != 0 {{ return 19; }}\n\
                 \x20       if !pubkey_eq((*acct_infos.add({acct_idx})).key, _derived_pda.as_ptr()) {{ return 19; }}\n",
                seeds.len(),
                seed_entries.join(", "),
                seeds.len()
            ));
        }
        out.push_str("    }\n");
    }

    if is_init {
        out.push_str("    if !has_signer || caller_pk.is_null() { return 13; }\n");
        out.push_str("    if kv_get(data, data_len, INIT_KEY) != 0 { return 5; }\n");
        out.push_str("    { let _rc = kv_set_pubkey(data, data_len, OWNER_KEY, &*(caller_pk as *const [u8; 32])); if _rc != 0 { return _rc; } }\n");
    } else {
        if requires_init {
            out.push_str("    if kv_get(data, data_len, INIT_KEY) == 0 { return 18; }\n");
        }
        if let Some(auth) = &func.auth_check {
            match auth {
                MirValue::Bool(true) => {
                    out.push_str("    // auth: anyone (permissionless)\n");
                }
                MirValue::Caller => {
                    out.push_str("    if !has_signer { return 13; }\n");
                }
                MirValue::Owner => {
                    out.push_str("    { let _owner_pk = kv_get_pubkey(data, data_len, OWNER_KEY); if !has_signer || caller_pk.is_null() || !pubkey_eq(caller_pk, _owner_pk.as_ptr()) { return 13; } }\n");
                }
                other => {
                    if let Some(expected_pk) = emit_rust_pubkey_expr(other, &record_types, &locals, &ty_info) {
                        out.push_str("    if !has_signer || caller_pk.is_null() { return 13; }\n");
                        out.push_str(&format!(
                            "    {{ let _auth_pk = {expected_pk}; if !pubkey_eq(caller_pk, _auth_pk.as_ptr()) && !is_signer_pubkey(signers, num_signers, &_auth_pk) {{ return 13; }} }}\n"
                        ));
                    } else {
                        let expected = emit_rust_value(other, &record_types, &locals, &ty_info);
                        out.push_str("    if !has_signer { return 13; }\n");
                        out.push_str(&format!(
                            "    if caller != ({expected}) && !is_signer_u128_hash(signers, num_signers, ({expected})) {{ return 13; }}\n"
                        ));
                    }
                }
            }
        }
    }

    // Reject destroyed record instances if any Destroy exists for that record type
    for (name, pty, _) in &func.params {
        if let MirType::Record(rec) = pty {
            if mod_info.destroyed_records.contains(rec) {
                let dkey = const_hash_key_128(&format!("__destroyed.{rec}"));
                let ident = sanitize_ident(name);
                out.push_str(&format!(
                    "    if kv_get(data, data_len, hash_combine_128(0x{dkey:032x}u128, {ident})) != 0 {{ return 12; }}\n"
                ));
            }
        }
    }

    // Automated keeper Clock sysvar interval guard (keyed per record ID when interval is a record field)
    if func.automated {
        let lr_base = const_hash_key_128(&format!("fn.{}.last_run", func.name));
        let lr_key_expr = match &func.automated_interval {
            Some(MirValue::Field { base, .. }) if record_types.contains_key(base) && locals.contains(base) => {
                let id_var = sanitize_ident(base);
                format!("hash_combine_128(0x{lr_base:032x}u128, {id_var})")
            }
            _ => format!("0x{lr_base:032x}u128"),
        };
        let next_ts_expr = match &func.automated_interval {
            Some(iv) => {
                let iv_expr = emit_rust_value(iv, &record_types, &locals, &ty_info);
                format!("match _now.checked_add({iv_expr}) {{ Some(v) => v, None => return 11 }}")
            }
            None => "_now".to_string(),
        };
        out.push_str(&format!(
            "    // automated keeper Clock sysvar interval guard\n\
             \x20   let _now = get_clock_timestamp();\n\
             \x20   let _lr_key = {lr_key_expr};\n\
             \x20   let _last_run = kv_get(data, data_len, _lr_key);\n\
             \x20   if _now < _last_run {{ return 16; }}\n\
             \x20   {{ let _next_ts = {next_ts_expr}; let _rc = kv_set(data, data_len, _lr_key, _next_ts); if _rc != 0 {{ return _rc; }} }}\n"
        ));
    }

    // Declare non-param locals initialized to 0
    for name in &locals {
        if !param_names.contains(name) {
            let ident = sanitize_ident(name);
            out.push_str(&format!("    let mut {ident}: u128 = 0;\n"));
            if matches!(ty_info.var_types.get(name), Some(MirType::Address)) {
                out.push_str(&format!("    let mut {ident}_pk: [u8; 32] = [0u8; 32];\n"));
            }
            if matches!(ty_info.var_types.get(name), Some(MirType::String | MirType::Bytes)) {
                out.push_str(&format!(
                    "    let mut {ident}_buf: [u8; MAX_BYTES_LEN] = [0u8; MAX_BYTES_LEN];\n\
                     \x20   let mut {ident}_len: usize = 0;\n"
                ));
            }
        }
    }

    // Multi-block CFG state machine
    let blocks: &[MirBlock] = &func.blocks;
    if blocks.is_empty() {
        if is_init {
            out.push_str("    { let _rc = kv_set(data, data_len, INIT_KEY, 1u128); if _rc != 0 { return _rc; } }\n");
        }
        out.push_str("    0\n}\n\n");
        return;
    }

    out.push_str(&format!("    let mut _bb: usize = {};\n", blocks[0].id));
    out.push_str("    loop {\n");
    out.push_str("        match _bb {\n");
    for bb in blocks {
        out.push_str(&format!("            {} => {{\n", bb.id));
        for stmt in &bb.stmts {
            emit_rust_stmt(out, stmt, &record_types, &locals, &ty_info, &mod_info.error_codes);
        }
        match &bb.terminator {
            MirTerminator::Return(Some(val)) => {
                if is_bytes_type(&func.ret_ty) || ty_info.is_bytes_val(val) {
                    if let Some((setup, ptr_expr, len_expr)) =
                        emit_rust_bytes_parts(val, &record_types, &locals, &ty_info, "_ret_b", "_ret_l")
                    {
                        out.push_str(&format!("                {setup}\n"));
                        if is_init {
                            out.push_str("                { let _rc = kv_set(data, data_len, INIT_KEY, 1u128); if _rc != 0 { return _rc; } }\n");
                        }
                        out.push_str(&format!(
                            "                set_return_bytes({ptr_expr}, {len_expr});\n"
                        ));
                        out.push_str("                return 0;\n");
                    } else {
                        let ve = emit_rust_value(val, &record_types, &locals, &ty_info);
                        out.push_str(&format!("                let _ret = {ve};\n"));
                        if is_init {
                            out.push_str("                { let _rc = kv_set(data, data_len, INIT_KEY, 1u128); if _rc != 0 { return _rc; } }\n");
                        }
                        out.push_str("                set_return_u128(_ret);\n");
                        out.push_str("                return 0;\n");
                    }
                } else if let Some(pk_expr) = emit_rust_pubkey_expr(val, &record_types, &locals, &ty_info)
                    .filter(|_| matches!(func.ret_ty, MirType::Address) || ty_info.is_address_val(val))
                {
                    out.push_str(&format!("                let _ret_pk = {pk_expr};\n"));
                    if is_init {
                        out.push_str("                { let _rc = kv_set(data, data_len, INIT_KEY, 1u128); if _rc != 0 { return _rc; } }\n");
                    }
                    out.push_str("                set_return_pubkey(&_ret_pk);\n");
                    out.push_str("                return 0;\n");
                } else {
                    let ve = emit_rust_value(val, &record_types, &locals, &ty_info);
                    out.push_str(&format!("                let _ret = {ve};\n"));
                    if is_init {
                        out.push_str("                { let _rc = kv_set(data, data_len, INIT_KEY, 1u128); if _rc != 0 { return _rc; } }\n");
                    }
                    out.push_str("                set_return_u128(_ret);\n");
                    out.push_str("                return 0;\n");
                }
            }
            MirTerminator::Return(None) => {
                if is_init {
                    out.push_str("                { let _rc = kv_set(data, data_len, INIT_KEY, 1u128); if _rc != 0 { return _rc; } }\n");
                }
                out.push_str("                return 0;\n");
            }
            MirTerminator::Jump(next) => {
                out.push_str(&format!("                _bb = {next};\n"));
            }
            MirTerminator::Branch { cond, then_bb, else_bb } => {
                let ce = emit_rust_value(cond, &record_types, &locals, &ty_info);
                out.push_str(&format!(
                    "                _bb = if ({ce}) != 0 {{ {then_bb} }} else {{ {else_bb} }};\n"
                ));
            }
            MirTerminator::Revert(_) => {
                out.push_str("                return 12;\n");
            }
            MirTerminator::RevertError(err_ref) => {
                if let Some(&code) = mod_info.error_codes.get(&err_ref.name) {
                    out.push_str(&format!(
                        "                sol_log_bytes(b\"{}\");\n                return {code};\n",
                        err_ref.name
                    ));
                } else {
                    out.push_str("                return 12;\n");
                }
            }
        }
        out.push_str("            }\n");
    }
    out.push_str("            _ => return 14,\n");
    out.push_str("        }\n");
    out.push_str("    }\n");
    out.push_str("}\n\n");
}


/// Emits a zero-dependency, `no_std`-compatible Rust SBF crate source
/// directly from `MirModule` for Agave 4.4.2 SBPF compilation via `cargo-build-sbf`.
///
/// Features:
/// - Full Solana SBPF entrypoint ABI deserialization (accounts, signers, writable flags, ix_data).
/// - Persistent open-addressed `(key: u128, val: u128)` KV store (32 bytes/slot) inside account 0's `data` buffer.
/// - 128-bit dual-hash keys (FNV-1a + orthogonal SplitMix) to eliminate practical 64-bit collisions.
/// - Full `u128` instruction argument decoding (16-byte LE per arg at `ix_data[1..]`) and `u128` return data.
/// - Per-record-ID keyed entity fields (`hash_combine_128(entity_field_key, record_id)`).
/// - Full `Dict` / `Map` and nested `Dict` indexing + `MapLiteral` initialization.
/// - Entity field defaults via `init` instruction (discriminant = `mir.functions.len()`).
/// - Checked `u128` arithmetic, `transfer`, `mint`, `burn`, `destroy`, `require`, `emit`, and `sol_set_return_data`.
pub fn emit_sbf_rust_crate(mir: &MirModule) -> String {
    validate_solana_mir(mir).unwrap_or_else(|e| panic!("{e}"));
    let mut out = String::new();
    out.push_str("#![no_std]\n\n");
    out.push_str(&format!(
        "//! Generated by zorkc for Solana SBF (Agave 4.4.2)\n//! Contract: {} (version {})\n\n",
        mir.name, mir.version
    ));

    out.push_str(
        r#"const NON_DUP_MARKER: u8 = 0xff;
const MAX_ACCOUNTS: usize = 16;
const KV_SLOT_BYTES: usize = 32; // (key: u128, val: u128)
const INIT_KEY: u128 = 0x5a4f_524b_494e_4954_5a4f_524b_494e_4955; // "ZORKINITZORKINIT" | 1
const OWNER_KEY: u128 = 0x5a4f_524b_4f57_4e53_5a4f_524b_4f57_4e53; // "ZORKOWNSZORKOWNS" | 1
const PUBKEY_HI_TAG: u128 = 0x5055_4232_5055_4232_5055_4232_5055_4233; // "PUB2PUB2PUB2PUB2" | 1
const BYTES_CHUNK_TAG: u128 = 0x4259_5445_4348_554e_4b5f_5441_4730_3031; // "BYTECHUNK_TAG001" | 1
const MAX_BYTES_LEN: usize = 256;
const SYSTEM_PROGRAM_ID: [u8; 32] = [0u8; 32];
const SPL_TOKEN_PROGRAM_ID: [u8; 32] = [
    6, 221, 246, 225, 215, 101, 161, 147, 217, 203, 225, 70, 206, 235, 121, 172,
    28, 180, 133, 237, 95, 91, 55, 145, 58, 140, 245, 133, 126, 255, 0, 169,
];

#[repr(C)]
#[derive(Clone, Copy)]
struct SolAccountMetaC {
    pubkey: *mut u8,
    is_writable: u8,
    is_signer: u8,
    _pad: [u8; 6],
}

#[repr(C)]
#[derive(Clone, Copy)]
struct SolAccountInfoC {
    key: *mut u8,
    lamports: *mut u64,
    data_len: u64,
    data: *mut u8,
    owner: *mut u8,
    rent_epoch: u64,
    is_signer: u8,
    is_writable: u8,
    executable: u8,
    _pad: [u8; 5],
}

#[repr(C)]
#[derive(Clone, Copy)]
struct SolInstructionC {
    program_id: *mut u8,
    accounts: *mut SolAccountMetaC,
    account_len: u64,
    data: *mut u8,
    data_len: u64,
}

#[repr(C)]
#[derive(Clone, Copy)]
struct SolSignerSeedC {
    addr: *const u8,
    len: u64,
}

#[repr(C)]
#[derive(Clone, Copy)]
struct SolSignerSeedsC {
    addr: *const SolSignerSeedC,
    len: u64,
}

#[cfg(target_os = "solana")]
#[panic_handler]
fn panic(_info: &core::panic::PanicInfo) -> ! {
    loop {}
}

#[cfg(target_os = "solana")]
#[allow(dead_code)]
const SYSCALL_SOL_LOG: u64 = 0x2075_59bd;
#[cfg(target_os = "solana")]
#[allow(dead_code)]
const SYSCALL_SOL_SET_RETURN_DATA: u64 = 0xa226_d3eb;
#[cfg(target_os = "solana")]
#[allow(dead_code)]
const SYSCALL_SOL_GET_CLOCK_SYSVAR: u64 = 0xd56b_5fe9;
#[cfg(target_os = "solana")]
#[allow(dead_code)]
const SYSCALL_ABORT: u64 = 0xb6fc_1a11;
#[cfg(target_os = "solana")]
#[allow(dead_code)]
const SYSCALL_SOL_INVOKE_SIGNED_C: u64 = 0xa22b_9c85;
#[cfg(target_os = "solana")]
#[allow(dead_code)]
const SYSCALL_SOL_CREATE_PROGRAM_ADDRESS: u64 = 0x9377_323c;
#[cfg(target_os = "solana")]
#[allow(dead_code)]
const SYSCALL_SOL_TRY_FIND_PROGRAM_ADDRESS: u64 = 0x4850_4a38;
#[cfg(target_os = "solana")]
#[allow(dead_code)]
const SYSCALL_SOL_SHA256: u64 = 0x11f4_9d86;

#[allow(dead_code)]
#[inline(always)]
unsafe fn pubkey_eq(a: *const u8, b: *const u8) -> bool {
    let mut i = 0usize;
    while i < 32 {
        if *a.add(i) != *b.add(i) {
            return false;
        }
        i += 1;
    }
    true
}

#[allow(dead_code)]
#[inline(always)]
unsafe fn kv_get_pubkey(data: *mut u8, data_len: usize, key: u128) -> [u8; 32] {
    let lo = kv_get(data, data_len, key).to_le_bytes();
    let hi = kv_get(data, data_len, hash_combine_128(key, PUBKEY_HI_TAG)).to_le_bytes();
    let mut out = [0u8; 32];
    let mut i = 0usize;
    while i < 16 {
        out[i] = lo[i];
        out[16 + i] = hi[i];
        i += 1;
    }
    out
}

#[allow(dead_code)]
#[inline(always)]
unsafe fn kv_set_pubkey(data: *mut u8, data_len: usize, key: u128, pk: &[u8; 32]) -> u64 {
    let mut lo_b = [0u8; 16];
    let mut hi_b = [0u8; 16];
    let mut i = 0usize;
    while i < 16 {
        lo_b[i] = pk[i];
        hi_b[i] = pk[16 + i];
        i += 1;
    }
    let rc1 = kv_set(data, data_len, key, u128::from_le_bytes(lo_b));
    if rc1 != 0 { return rc1; }
    kv_set(data, data_len, hash_combine_128(key, PUBKEY_HI_TAG), u128::from_le_bytes(hi_b))
}

#[allow(dead_code)]
#[inline(always)]
unsafe fn kv_get_pubkey_hash(data: *mut u8, data_len: usize, key: u128) -> u128 {
    let pk = kv_get_pubkey(data, data_len, key);
    hash_pubkey(pk.as_ptr())
}

#[allow(dead_code)]
#[inline(always)]
unsafe fn bytes_eq(a: *const u8, a_len: usize, b: *const u8, b_len: usize) -> bool {
    if a_len != b_len {
        return false;
    }
    let mut i = 0usize;
    while i < a_len {
        if *a.add(i) != *b.add(i) {
            return false;
        }
        i += 1;
    }
    true
}

#[allow(dead_code)]
#[inline(always)]
unsafe fn read_arg_bytes(
    ix_data: *const u8,
    ix_len: usize,
    off: &mut usize,
    out: &mut [u8; MAX_BYTES_LEN],
) -> Result<usize, u64> {
    let after_len = match (*off).checked_add(4) {
        Some(v) if v <= ix_len => v,
        _ => return Err(9),
    };
    let len_u32 = core::ptr::read_unaligned(ix_data.add(*off) as *const u32);
    let len = len_u32 as usize;
    if len > MAX_BYTES_LEN {
        return Err(9);
    }
    let end = match after_len.checked_add(len) {
        Some(v) if v <= ix_len => v,
        _ => return Err(9),
    };
    let mut i = 0usize;
    while i < len {
        out[i] = *ix_data.add(after_len + i);
        i += 1;
    }
    *off = end;
    Ok(len)
}

#[allow(dead_code)]
#[inline(always)]
unsafe fn kv_set_bytes(
    data: *mut u8,
    data_len: usize,
    key: u128,
    ptr: *const u8,
    len: usize,
) -> u64 {
    if len > MAX_BYTES_LEN {
        return 9;
    }
    let old_len_raw = kv_get(data, data_len, key);
    let old_len = if old_len_raw > (MAX_BYTES_LEN as u128) {
        MAX_BYTES_LEN
    } else {
        old_len_raw as usize
    };
    let old_chunks = (old_len + 15) / 16;
    let new_chunks = (len + 15) / 16;
    let rc_len = kv_set(data, data_len, key, len as u128);
    if rc_len != 0 {
        return rc_len;
    }
    let base_ck = hash_combine_128(key, BYTES_CHUNK_TAG);
    let mut ci = 0usize;
    while ci < new_chunks {
        let mut chunk = [0u8; 16];
        let start = ci * 16;
        let rem = len - start;
        let take = if rem < 16 { rem } else { 16 };
        let mut j = 0usize;
        while j < take {
            chunk[j] = *ptr.add(start + j);
            j += 1;
        }
        let ck = hash_combine_128(base_ck, ci as u128);
        let rc = kv_set(data, data_len, ck, u128::from_le_bytes(chunk));
        if rc != 0 {
            return rc;
        }
        ci += 1;
    }
    while ci < old_chunks {
        let ck = hash_combine_128(base_ck, ci as u128);
        let rc = kv_set(data, data_len, ck, 0u128);
        if rc != 0 {
            return rc;
        }
        ci += 1;
    }
    0
}

#[allow(dead_code)]
#[inline(always)]
unsafe fn kv_get_bytes(
    data: *mut u8,
    data_len: usize,
    key: u128,
    out: &mut [u8; MAX_BYTES_LEN],
) -> usize {
    let len_raw = kv_get(data, data_len, key);
    let len = if len_raw > (MAX_BYTES_LEN as u128) {
        MAX_BYTES_LEN
    } else {
        len_raw as usize
    };
    let num_chunks = (len + 15) / 16;
    let base_ck = hash_combine_128(key, BYTES_CHUNK_TAG);
    let mut ci = 0usize;
    while ci < num_chunks {
        let ck = hash_combine_128(base_ck, ci as u128);
        let chunk = kv_get(data, data_len, ck).to_le_bytes();
        let start = ci * 16;
        let rem = len - start;
        let take = if rem < 16 { rem } else { 16 };
        let mut j = 0usize;
        while j < take {
            out[start + j] = chunk[j];
            j += 1;
        }
        ci += 1;
    }
    len
}

#[allow(dead_code)]
#[inline(always)]
unsafe fn set_return_bytes(ptr: *const u8, len: usize) {
    let n = if len > MAX_BYTES_LEN { MAX_BYTES_LEN } else { len };
    let mut buf = [0u8; MAX_BYTES_LEN + 4];
    let lb = (n as u32).to_le_bytes();
    buf[0] = lb[0];
    buf[1] = lb[1];
    buf[2] = lb[2];
    buf[3] = lb[3];
    let mut i = 0usize;
    while i < n {
        buf[4 + i] = *ptr.add(i);
        i += 1;
    }
    #[cfg(target_os = "solana")]
    {
        let f: extern "C" fn(*const u8, u64) =
            core::mem::transmute(SYSCALL_SOL_SET_RETURN_DATA);
        f(buf.as_ptr(), (4 + n) as u64);
    }
    #[cfg(not(target_os = "solana"))]
    {
        let _ = buf;
    }
}

#[allow(dead_code)]
#[inline(always)]
unsafe fn sol_create_program_address_raw(
    seeds: *const SolSignerSeedC,
    seeds_len: u64,
    program_id: *const u8,
    out_pda: *mut u8,
) -> u64 {
    #[cfg(target_os = "solana")]
    {
        let f: extern "C" fn(*const SolSignerSeedC, u64, *const u8, *mut u8) -> u64 =
            core::mem::transmute(SYSCALL_SOL_CREATE_PROGRAM_ADDRESS);
        f(seeds, seeds_len, program_id, out_pda)
    }
    #[cfg(not(target_os = "solana"))]
    {
        let _ = (seeds, seeds_len, program_id, out_pda);
        1
    }
}

#[allow(dead_code)]
#[inline(always)]
unsafe fn sol_try_find_program_address_raw(
    seeds: *const SolSignerSeedC,
    seeds_len: u64,
    program_id: *const u8,
    out_pda: *mut u8,
    out_bump: *mut u8,
) -> u64 {
    #[cfg(target_os = "solana")]
    {
        let f: extern "C" fn(*const SolSignerSeedC, u64, *const u8, *mut u8, *mut u8) -> u64 =
            core::mem::transmute(SYSCALL_SOL_TRY_FIND_PROGRAM_ADDRESS);
        f(seeds, seeds_len, program_id, out_pda, out_bump)
    }
    #[cfg(not(target_os = "solana"))]
    {
        let _ = (seeds, seeds_len, program_id, out_pda, out_bump);
        1
    }
}

#[allow(dead_code)]
#[inline(always)]
unsafe fn sol_invoke_signed_c_raw(
    ix: *const SolInstructionC,
    account_infos: *const SolAccountInfoC,
    num_infos: u64,
    signer_seeds: *const SolSignerSeedsC,
    num_signer_seeds: u64,
) -> u64 {
    #[cfg(target_os = "solana")]
    {
        let f: extern "C" fn(*const SolInstructionC, *const SolAccountInfoC, u64, *const SolSignerSeedsC, u64) -> u64 =
            core::mem::transmute(SYSCALL_SOL_INVOKE_SIGNED_C);
        f(ix, account_infos, num_infos, signer_seeds, num_signer_seeds)
    }
    #[cfg(not(target_os = "solana"))]
    {
        let _ = (ix, account_infos, num_infos, signer_seeds, num_signer_seeds);
        1
    }
}

#[allow(dead_code)]
#[inline(always)]
unsafe fn cpi_invoke_zork(
    acct_infos: *const SolAccountInfoC,
    num_accounts: usize,
    _caller_program_id: *const u8,
    ix_data: *const u8,
    ix_len: usize,
) -> u64 {
    if num_accounts < 3 {
        return 1;
    }
    let prog_info = *acct_infos.add(1);
    let state_info = *acct_infos.add(2);
    // Reject non-executable callee program account
    if prog_info.executable == 0 {
        return 8;
    }
    // Reject spoofed/wrong-owner callee state account
    if !pubkey_eq(state_info.owner, prog_info.key) {
        return 8;
    }
    let mut metas = [
        SolAccountMetaC { pubkey: state_info.key, is_writable: 1, is_signer: 0, _pad: [0; 6] },
        SolAccountMetaC { pubkey: state_info.key, is_writable: 0, is_signer: 0, _pad: [0; 6] },
    ];
    let mut n_metas: u64 = 1;
    if num_accounts >= 4 {
        let a3 = *acct_infos.add(3);
        metas[1] = SolAccountMetaC {
            pubkey: a3.key,
            is_writable: a3.is_writable,
            is_signer: a3.is_signer,
            _pad: [0; 6],
        };
        n_metas = 2;
    }
    let ix = SolInstructionC {
        program_id: prog_info.key,
        accounts: metas.as_mut_ptr(),
        account_len: n_metas,
        data: ix_data as *mut u8,
        data_len: ix_len as u64,
    };
    sol_invoke_signed_c_raw(&ix, acct_infos, num_accounts as u64, core::ptr::null(), 0)
}

#[allow(dead_code)]
#[inline(always)]
unsafe fn sol_system_create_account(
    acct_infos: *const SolAccountInfoC,
    num_accounts: usize,
    lamports: u64,
    space: u64,
    owner_program_id: *const u8,
    program_id: *const u8,
) -> u64 {
    if num_accounts < 3 {
        return 1;
    }
    let payer = *acct_infos.add(1);
    let new_acct = *acct_infos.add(2);
    let mut metas = [
        SolAccountMetaC { pubkey: payer.key, is_writable: 1, is_signer: 1, _pad: [0; 6] },
        SolAccountMetaC { pubkey: new_acct.key, is_writable: 1, is_signer: 1, _pad: [0; 6] },
    ];
    let mut data = [0u8; 52];
    let lb = lamports.to_le_bytes();
    let sb = space.to_le_bytes();
    let mut i = 0usize;
    while i < 8 {
        data[4 + i] = lb[i];
        data[12 + i] = sb[i];
        i += 1;
    }
    let mut oi = 0usize;
    while oi < 32 {
        data[20 + oi] = *owner_program_id.add(oi);
        oi += 1;
    }
    let mut sys_id = SYSTEM_PROGRAM_ID;
    let ix = SolInstructionC {
        program_id: sys_id.as_mut_ptr(),
        accounts: metas.as_mut_ptr(),
        account_len: 2,
        data: data.as_mut_ptr(),
        data_len: 52,
    };
    if new_acct.is_signer == 0 {
        return sol_invoke_signed_if_pda(&ix, acct_infos, num_accounts, new_acct.key, program_id);
    }
    sol_invoke_signed_c_raw(&ix, acct_infos, num_accounts as u64, core::ptr::null(), 0)
}

#[allow(dead_code)]
#[inline(always)]
unsafe fn sol_spl_initialize_mint(
    acct_infos: *const SolAccountInfoC,
    num_accounts: usize,
    decimals: u8,
    mint_auth: *const u8,
) -> u64 {
    if num_accounts < 3 {
        return 1;
    }
    let mint = *acct_infos.add(1);
    let rent = *acct_infos.add(2);
    if mint.is_writable == 0 {
        return 7;
    }
    if !pubkey_eq(mint.owner, SPL_TOKEN_PROGRAM_ID.as_ptr()) {
        return 8;
    }
    let mut metas = [
        SolAccountMetaC { pubkey: mint.key, is_writable: 1, is_signer: 0, _pad: [0; 6] },
        SolAccountMetaC { pubkey: rent.key, is_writable: 0, is_signer: 0, _pad: [0; 6] },
    ];
    let mut data = [0u8; 67];
    data[0] = 0; // InitializeMint
    data[1] = decimals;
    let mut i = 0usize;
    while i < 32 {
        data[2 + i] = *mint_auth.add(i);
        i += 1;
    }
    let mut spl_id = SPL_TOKEN_PROGRAM_ID;
    let ix = SolInstructionC {
        program_id: spl_id.as_mut_ptr(),
        accounts: metas.as_mut_ptr(),
        account_len: 2,
        data: data.as_mut_ptr(),
        data_len: 67,
    };
    sol_invoke_signed_c_raw(&ix, acct_infos, num_accounts as u64, core::ptr::null(), 0)
}

#[allow(dead_code)]
#[inline(always)]
unsafe fn sol_spl_op_9(
    acct_infos: *const SolAccountInfoC,
    num_accounts: usize,
    op: u8,
    amount: u64,
    program_id: *const u8,
) -> u64 {
    if num_accounts < 4 {
        return 1;
    }
    let a1 = *acct_infos.add(1);
    let a2 = *acct_infos.add(2);
    let a3 = *acct_infos.add(3);
    if a1.is_writable == 0 || a2.is_writable == 0 {
        return 7;
    }
    if !pubkey_eq(a1.owner, SPL_TOKEN_PROGRAM_ID.as_ptr())
        || !pubkey_eq(a2.owner, SPL_TOKEN_PROGRAM_ID.as_ptr())
    {
        return 8;
    }
    let mut metas = [
        SolAccountMetaC { pubkey: a1.key, is_writable: 1, is_signer: 0, _pad: [0; 6] },
        SolAccountMetaC { pubkey: a2.key, is_writable: 1, is_signer: 0, _pad: [0; 6] },
        SolAccountMetaC { pubkey: a3.key, is_writable: 0, is_signer: 1, _pad: [0; 6] },
    ];
    let mut data = [0u8; 9];
    data[0] = op;
    let ab = amount.to_le_bytes();
    let mut i = 0usize;
    while i < 8 {
        data[1 + i] = ab[i];
        i += 1;
    }
    let mut spl_id = SPL_TOKEN_PROGRAM_ID;
    let ix = SolInstructionC {
        program_id: spl_id.as_mut_ptr(),
        accounts: metas.as_mut_ptr(),
        account_len: 3,
        data: data.as_mut_ptr(),
        data_len: 9,
    };
    if a3.is_signer == 0 {
        return sol_invoke_signed_if_pda(&ix, acct_infos, num_accounts, a3.key, program_id);
    }
    sol_invoke_signed_c_raw(&ix, acct_infos, num_accounts as u64, core::ptr::null(), 0)
}

#[allow(dead_code)]
#[inline(always)]
unsafe fn sol_spl_mint_to(
    acct_infos: *const SolAccountInfoC,
    num_accounts: usize,
    amount: u64,
    program_id: *const u8,
) -> u64 {
    sol_spl_op_9(acct_infos, num_accounts, 7, amount, program_id)
}

#[allow(dead_code)]
#[inline(always)]
unsafe fn sol_spl_transfer(
    acct_infos: *const SolAccountInfoC,
    num_accounts: usize,
    amount: u64,
    program_id: *const u8,
) -> u64 {
    sol_spl_op_9(acct_infos, num_accounts, 3, amount, program_id)
}

#[allow(dead_code)]
#[inline(always)]
unsafe fn sol_spl_burn(
    acct_infos: *const SolAccountInfoC,
    num_accounts: usize,
    amount: u64,
    program_id: *const u8,
) -> u64 {
    sol_spl_op_9(acct_infos, num_accounts, 8, amount, program_id)
}

#[allow(dead_code)]
#[inline(always)]
fn sol_abort() -> ! {
    #[cfg(target_os = "solana")]
    unsafe {
        let f: extern "C" fn() -> ! = core::mem::transmute(SYSCALL_ABORT);
        f()
    }
    #[cfg(not(target_os = "solana"))]
    panic!("zork runtime abort")
}

#[allow(dead_code)]
#[inline(always)]
fn get_clock_timestamp() -> u128 {
    #[cfg(target_os = "solana")]
    unsafe {
        let mut clock_buf = [0u8; 40];
        let f: extern "C" fn(*mut u8) -> u64 = core::mem::transmute(SYSCALL_SOL_GET_CLOCK_SYSVAR);
        if f(clock_buf.as_mut_ptr()) != 0 {
            sol_abort();
        }
        // unix_timestamp: i64 at offset 32
        let ts = core::ptr::read_unaligned(clock_buf.as_ptr().add(32) as *const i64);
        if ts < 0 { 0u128 } else { ts as u128 }
    }
    #[cfg(not(target_os = "solana"))]
    0u128
}

#[allow(dead_code)]
#[inline(always)]
unsafe fn pubkey_is_zero(ptr: *const u8) -> bool {
    let mut i = 0usize;
    while i < 32 {
        if *ptr.add(i) != 0 {
            return false;
        }
        i += 1;
    }
    true
}

#[allow(dead_code)]
#[inline(always)]
unsafe fn copy_pubkey32(dst: *mut u8, src: *const u8) {
    let mut i = 0usize;
    while i < 32 {
        *dst.add(i) = *src.add(i);
        i += 1;
    }
}

#[allow(dead_code)]
#[inline(always)]
unsafe fn set_return_pubkey(pk: &[u8; 32]) {
    #[cfg(target_os = "solana")]
    {
        let f: extern "C" fn(*const u8, u64) =
            core::mem::transmute(SYSCALL_SOL_SET_RETURN_DATA);
        f(pk.as_ptr(), 32);
    }
    #[cfg(not(target_os = "solana"))]
    {
        let _ = pk;
    }
}

#[allow(dead_code)]
#[inline(always)]
unsafe fn is_signer_pubkey(signers: &[[u8; 32]; MAX_ACCOUNTS], num_signers: usize, expected: &[u8; 32]) -> bool {
    let mut i = 0;
    while i < num_signers {
        if pubkey_eq(signers[i].as_ptr(), expected.as_ptr()) {
            return true;
        }
        i += 1;
    }
    false
}

#[allow(dead_code)]
#[inline(always)]
unsafe fn is_signer_u128_hash(signers: &[[u8; 32]; MAX_ACCOUNTS], num_signers: usize, expected: u128) -> bool {
    let mut i = 0;
    while i < num_signers {
        if hash_pubkey(signers[i].as_ptr()) == expected {
            return true;
        }
        i += 1;
    }
    false
}

#[allow(dead_code)]
#[inline(always)]
fn sol_log_bytes(msg: &[u8]) {
    #[cfg(target_os = "solana")]
    unsafe {
        let f: extern "C" fn(*const u8, u64) = core::mem::transmute(SYSCALL_SOL_LOG);
        f(msg.as_ptr(), msg.len() as u64);
    }
    #[cfg(not(target_os = "solana"))]
    let _ = msg;
}

#[allow(dead_code)]
#[inline(always)]
fn sol_log_u128(val: u128) {
    const HEX: &[u8; 16] = b"0123456789abcdef";
    let mut buf = [0u8; 34];
    buf[0] = b'0';
    buf[1] = b'x';
    let mut i = 0usize;
    while i < 32 {
        let shift = (31 - i) * 4;
        buf[2 + i] = HEX[((val >> shift) & 0xf) as usize];
        i += 1;
    }
    sol_log_bytes(&buf);
}

#[allow(dead_code)]
#[inline(always)]
fn set_return_u128(val: u128) {
    #[cfg(target_os = "solana")]
    unsafe {
        let f: extern "C" fn(*const u8, u64) = core::mem::transmute(SYSCALL_SOL_SET_RETURN_DATA);
        let bytes = val.to_le_bytes();
        f(bytes.as_ptr(), 16);
    }
    #[cfg(not(target_os = "solana"))]
    let _ = val;
}

#[inline(always)]
fn hash_combine_128(seed: u128, val: u128) -> u128 {
    let mut lo = seed as u64;
    let mut hi = (seed >> 64) as u64;
    let bytes = val.to_le_bytes();
    let mut i = 0;
    while i < 16 {
        let b = bytes[i] as u64;
        lo ^= b;
        lo = lo.wrapping_mul(0x100000001b3);
        hi ^= b.wrapping_add(0x9e3779b97f4a7c15);
        hi = hi.rotate_left(13).wrapping_mul(0xbf58476d1ce4e5b9);
        i += 1;
    }
    hi ^= lo.rotate_right(17);
    hi = hi.wrapping_mul(0x94d049bb133111eb);
    (((hi as u128) << 64) | (lo as u128)) | 1
}

#[inline(always)]
unsafe fn hash_pubkey(ptr: *const u8) -> u128 {
    let mut lo: u64 = 0xcbf29ce484222325;
    let mut hi: u64 = 0x84222325cbf29ce4;
    let mut i = 0;
    while i < 32 {
        let b = *ptr.add(i) as u64;
        lo ^= b;
        lo = lo.wrapping_mul(0x100000001b3);
        hi ^= b.wrapping_add(0x9e3779b97f4a7c15);
        hi = hi.rotate_left(13).wrapping_mul(0xbf58476d1ce4e5b9);
        i += 1;
    }
    hi ^= lo.rotate_right(17);
    hi = hi.wrapping_mul(0x94d049bb133111eb);
    (((hi as u128) << 64) | (lo as u128)) | 1
}

#[inline(always)]
unsafe fn read_u64(ptr: *const u8) -> u64 {
    core::ptr::read_unaligned(ptr as *const u64)
}

#[inline(always)]
unsafe fn read_u128(ptr: *const u8) -> u128 {
    core::ptr::read_unaligned(ptr as *const u128)
}

#[inline(always)]
unsafe fn write_u128(ptr: *mut u8, val: u128) {
    core::ptr::write_unaligned(ptr as *mut u128, val);
}

#[allow(dead_code)]
#[inline(always)]
unsafe fn read_arg_u128(ix_data: *const u8, ix_len: usize, arg_idx: usize) -> u128 {
    read_arg_u128_at(ix_data, ix_len, 1 + arg_idx * 16)
}

#[allow(dead_code)]
#[inline(always)]
unsafe fn read_arg_u128_at(ix_data: *const u8, ix_len: usize, off: usize) -> u128 {
    if off + 16 > ix_len {
        sol_abort();
    }
    read_u128(ix_data.add(off))
}

#[allow(dead_code)]
#[inline(always)]
unsafe fn read_arg_pubkey(ix_data: *const u8, ix_len: usize, off: usize) -> [u8; 32] {
    if off + 32 > ix_len {
        sol_abort();
    }
    let mut out = [0u8; 32];
    copy_pubkey32(out.as_mut_ptr(), ix_data.add(off));
    out
}

#[inline(always)]
unsafe fn kv_get(data: *mut u8, data_len: usize, key: u128) -> u128 {
    let slots = data_len / KV_SLOT_BYTES;
    if slots == 0 {
        sol_abort();
    }
    let k = key | 1;
    let start = ((k as u64) as usize) % slots;
    let mut step = 0;
    while step < slots {
        let idx = (start + step) % slots;
        let off = idx * KV_SLOT_BYTES;
        let sk = read_u128(data.add(off));
        if sk == k {
            return read_u128(data.add(off + 16));
        }
        if sk == 0 {
            return 0;
        }
        step += 1;
    }
    // Table is completely full: abort instead of silently returning 0
    sol_abort()
}

#[inline(always)]
unsafe fn kv_set(data: *mut u8, data_len: usize, key: u128, val: u128) -> u64 {
    let slots = data_len / KV_SLOT_BYTES;
    if slots == 0 {
        return 4;
    }
    let k = key | 1;
    let start = ((k as u64) as usize) % slots;
    let mut step = 0;
    while step < slots {
        let idx = (start + step) % slots;
        let off = idx * KV_SLOT_BYTES;
        let sk = read_u128(data.add(off));
        if sk == k || sk == 0 {
            write_u128(data.add(off), k);
            write_u128(data.add(off + 16), val);
            return 0;
        }
        step += 1;
    }
    4
}

"#,
    );

    let mod_info = ModuleTypeInfo::from_mir(mir);
    let has_init = mir.init.is_some();
    let all_lit_pdas = all_literal_pda_seeds(mir);

    if !all_lit_pdas.is_empty() {
        out.push_str(
            "#[allow(dead_code)]\n\
             #[inline(always)]\n\
             unsafe fn sol_invoke_signed_if_pda(\n\
             \x20   ix: *const SolInstructionC,\n\
             \x20   acct_infos: *const SolAccountInfoC,\n\
             \x20   num_accounts: usize,\n\
             \x20   signer_key: *const u8,\n\
             \x20   program_id: *const u8,\n\
             ) -> u64 {\n\
             \x20   let mut _derived = [0u8; 32];\n\
             \x20   let mut _bump_buf = [0u8; 1];\n",
        );
        for (ei, (rec_name, seeds)) in all_lit_pdas.iter().enumerate() {
            out.push_str(&format!("    // Try PDA entity '{rec_name}'\n"));
            for (si, s) in seeds.iter().enumerate() {
                out.push_str(&format!(
                    "    let _sb_{ei}_{si}: &[u8] = {};\n",
                    format_byte_slice_rs(s)
                ));
            }
            let find_entries: Vec<String> = (0..seeds.len())
                .map(|si| {
                    format!("SolSignerSeedC {{ addr: _sb_{ei}_{si}.as_ptr(), len: _sb_{ei}_{si}.len() as u64 }}")
                })
                .collect();
            let mut sign_entries = find_entries.clone();
            sign_entries.push("SolSignerSeedC { addr: _bump_buf.as_ptr(), len: 1u64 }".to_string());
            out.push_str(&format!(
                "    let _find_seeds_{ei}: [SolSignerSeedC; {}] = [{}];\n\
                 \x20   let _frc_{ei} = sol_try_find_program_address_raw(_find_seeds_{ei}.as_ptr(), {}u64, program_id, _derived.as_mut_ptr(), _bump_buf.as_mut_ptr());\n\
                 \x20   if _frc_{ei} == 0 && pubkey_eq(signer_key, _derived.as_ptr()) {{\n\
                 \x20       let _sign_seeds_{ei}: [SolSignerSeedC; {}] = [{}];\n\
                 \x20       let _group = [SolSignerSeedsC {{ addr: _sign_seeds_{ei}.as_ptr(), len: {}u64 }}];\n\
                 \x20       return sol_invoke_signed_c_raw(ix, acct_infos, num_accounts as u64, _group.as_ptr(), 1u64);\n\
                 \x20   }}\n",
                seeds.len(),
                find_entries.join(", "),
                seeds.len(),
                seeds.len() + 1,
                sign_entries.join(", "),
                seeds.len() + 1,
            ));
        }
        out.push_str("    sol_invoke_signed_c_raw(ix, acct_infos, num_accounts as u64, core::ptr::null(), 0)\n}\n\n");
    } else {
        out.push_str(
            "#[allow(dead_code)]\n\
             #[inline(always)]\n\
             unsafe fn sol_invoke_signed_if_pda(\n\
             \x20   ix: *const SolInstructionC,\n\
             \x20   acct_infos: *const SolAccountInfoC,\n\
             \x20   num_accounts: usize,\n\
             \x20   _signer_key: *const u8,\n\
             \x20   _program_id: *const u8,\n\
             ) -> u64 {\n\
             \x20   sol_invoke_signed_c_raw(ix, acct_infos, num_accounts as u64, core::ptr::null(), 0)\n\
             }\n\n",
        );
    }
    if let Some(init) = &mir.init {
        let init_pda_checks = resolve_func_pda_checks(mir, init);
        emit_rust_function(&mut out, "zork_init", init, true, false, &mod_info, &init_pda_checks);
    }

    for (idx, func) in mir.functions.iter().enumerate() {
        let fn_sym = format!("zork_action_{idx}");
        let fn_pda_checks = resolve_func_pda_checks(mir, func);
        emit_rust_function(&mut out, &fn_sym, func, false, has_init, &mod_info, &fn_pda_checks);
    }

    out.push_str(
        r#"#[no_mangle]
pub unsafe extern "C" fn entrypoint(input: *mut u8) -> u64 {
    if input.is_null() { return 1; }
    let mut off: usize = 0;
    let num_accounts = read_u64(input.add(off)) as usize;
    off += 8;
    if num_accounts == 0 { return 2; }
    if num_accounts > MAX_ACCOUNTS { return 1; }

    let mut state_data: *mut u8 = core::ptr::null_mut();
    let mut state_len: usize = 0;
    let mut state_writable: bool = false;
    let mut state_owner: *const u8 = core::ptr::null();
    let mut caller: u128 = 0;
    let mut caller_pk: *const u8 = core::ptr::null();
    let mut has_signer: bool = false;
    let mut signers: [[u8; 32]; MAX_ACCOUNTS] = [[0u8; 32]; MAX_ACCOUNTS];
    let mut num_signers: usize = 0;
    let mut acct_infos: [SolAccountInfoC; MAX_ACCOUNTS] = [SolAccountInfoC {
        key: core::ptr::null_mut(),
        lamports: core::ptr::null_mut(),
        data_len: 0,
        data: core::ptr::null_mut(),
        owner: core::ptr::null_mut(),
        rent_epoch: 0,
        is_signer: 0,
        is_writable: 0,
        executable: 0,
        _pad: [0; 5],
    }; MAX_ACCOUNTS];

    let mut i: usize = 0;
    while i < num_accounts {
        let dup_info = *input.add(off);
        if dup_info == NON_DUP_MARKER {
            let is_signer = *input.add(off + 1) != 0;
            let is_writable = *input.add(off + 2) != 0;
            let executable = *input.add(off + 3);
            let key_ptr = input.add(off + 8);
            let owner_ptr = input.add(off + 8 + 32);
            let lamports_ptr = input.add(off + 8 + 32 + 32) as *mut u64;
            // skip executable(1) + original_data_len(4) + key(32) + owner(32) + lamports(8)
            off += 8 + 32 + 32 + 8;
            let data_len = read_u64(input.add(off)) as usize;
            off += 8;
            let data_ptr = input.add(off);
            if i < MAX_ACCOUNTS {
                acct_infos[i] = SolAccountInfoC {
                    key: key_ptr,
                    lamports: lamports_ptr,
                    data_len: data_len as u64,
                    data: data_ptr,
                    owner: owner_ptr,
                    rent_epoch: 0,
                    is_signer: if is_signer { 1 } else { 0 },
                    is_writable: if is_writable { 1 } else { 0 },
                    executable,
                    _pad: [0; 5],
                };
            }
            if i == 0 && i < MAX_ACCOUNTS {
                state_data = data_ptr;
                state_len = data_len;
                state_writable = is_writable;
                state_owner = owner_ptr;
            }
            if is_signer {
                let pk_hash = hash_pubkey(key_ptr);
                if !has_signer {
                    has_signer = true;
                    caller = pk_hash;
                    caller_pk = key_ptr;
                }
                if num_signers < MAX_ACCOUNTS {
                    copy_pubkey32(signers[num_signers].as_mut_ptr(), key_ptr);
                    num_signers += 1;
                }
            }
            off += data_len;
            // MAX_PERMITTED_DATA_INCREASE = 10_240 in Solana runtime ABI
            off += 10_240;
            // Align to 8 bytes
            let rem = off % 8;
            if rem != 0 { off += 8 - rem; }
            // Skip rent_epoch (8 bytes)
            off += 8;
        } else {
            let dup_idx = dup_info as usize;
            if i < MAX_ACCOUNTS && dup_idx < i {
                acct_infos[i] = acct_infos[dup_idx];
            }
            off += 8;
        }
        i += 1;
    }

    if state_data.is_null() || state_owner.is_null() { return 2; }
    let ix_len = read_u64(input.add(off)) as usize;
    off += 8;
    if ix_len == 0 { return 3; }
    let ix_data = input.add(off);
    let program_id = ix_data.add(ix_len);
    // Verify state account is owned by this program
    if !pubkey_eq(state_owner, program_id) {
        return 8;
    }
    let disc = *ix_data;

    // Require account 0 writable for mutating instructions
    match disc {
"#,
    );

    if mir.init.is_some() {
        let init_disc = mir.functions.len();
        out.push_str(&format!(
            "        {init_disc} => {{ if !state_writable {{ return 7; }} zork_init(state_data, state_len, ix_data, ix_len, caller, caller_pk, has_signer, &signers, num_signers, num_accounts, program_id, acct_infos.as_ptr()) }}\n"
        ));
    }

    for (idx, func) in mir.functions.iter().enumerate() {
        let fn_sym = format!("zork_action_{idx}");
        if func.is_action {
            out.push_str(&format!(
                "        {idx} => {{ if !state_writable {{ return 7; }} {fn_sym}(state_data, state_len, ix_data, ix_len, caller, caller_pk, has_signer, &signers, num_signers, num_accounts, program_id, acct_infos.as_ptr()) }}\n"
            ));
        } else {
            out.push_str(&format!(
                "        {idx} => {fn_sym}(state_data, state_len, ix_data, ix_len, caller, caller_pk, has_signer, &signers, num_signers, num_accounts, program_id, acct_infos.as_ptr()),\n"
            ));
        }
    }

    out.push_str("        _ => 15,\n");
    out.push_str("    }\n}\n");
    out
}

