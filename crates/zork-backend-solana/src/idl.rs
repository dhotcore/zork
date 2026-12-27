//! Solana IDL JSON emission from MIR.

use std::collections::BTreeMap;
use zork_ir::mir::{MirModule, MirType, MirValue};

use crate::type_info::{func_has_external_call, validate_solana_mir};

fn solana_type_name(ty: &MirType) -> String {
    match ty {
        MirType::Bool => "bool".into(),
        MirType::Uint(b) => format!("u{b}"),
        MirType::Int(b) => format!("i{b}"),
        MirType::Amount { bits, .. } => format!("u{bits}"),
        MirType::Address => "pubkey".into(),
        MirType::String => "string".into(),
        MirType::Bytes => "bytes".into(),
        MirType::List(e) => format!("vec<{}>", solana_type_name(e)),
        MirType::Array { elem, len } => format!("[{}; {len}]", solana_type_name(elem)),
        MirType::Map { key, value } => format!("map<{},{}>", solana_type_name(key), solana_type_name(value)),
        MirType::Record(r) => format!("account<{r}>"),
        MirType::Unit => "()".into(),
    }
}

fn format_idl_seed_json(seed: &MirValue) -> String {
    match seed {
        MirValue::Str(s) => format!(r#"{{"kind":"const","value":"{}"}}"#, json_escape_idl(s)),
        MirValue::Int(n) => format!(r#"{{"kind":"const","value":"{n}"}}"#),
        MirValue::Local(n) => format!(r#"{{"kind":"arg","path":"{}"}}"#, json_escape_idl(n)),
        MirValue::Field { base, field } => {
            format!(
                r#"{{"kind":"account","path":"{}.{}"}}"#,
                json_escape_idl(base),
                json_escape_idl(field)
            )
        }
        _ => r#"{"kind":"dynamic"}"#.to_string(),
    }
}

fn json_escape_idl(s: &str) -> String {
    let mut out = String::with_capacity(s.len());
    for ch in s.chars() {
        match ch {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            c if c.is_control() => out.push_str(&format!("\\u{:04x}", c as u32)),
            c => out.push(c),
        }
    }
    out
}

fn idl_errors_json() -> &'static str {
    concat!(
        r#"[{"code":1,"name":"InvalidAccountCount","msg":"Account count exceeds MAX_ACCOUNTS or CPI account index is out of bounds"},"#,
        r#"{"code":2,"name":"MissingStateAccount","msg":"Program state account is missing or uninitialized"},"#,
        r#"{"code":3,"name":"EmptyInstructionData","msg":"Instruction data is empty"},"#,
        r#"{"code":4,"name":"StorageFull","msg":"KV store has no slots or is full"},"#,
        r#"{"code":5,"name":"AlreadyInitialized","msg":"Contract is already initialized"},"#,
        r#"{"code":6,"name":"DivisionByZero","msg":"Division or remainder by zero or signed overflow"},"#,
        r#"{"code":7,"name":"AccountNotWritable","msg":"Required writable account is read-only"},"#,
        r#"{"code":8,"name":"InvalidAccountOwner","msg":"Account owner or executable check failed"},"#,
        r#"{"code":9,"name":"InvalidInstructionData","msg":"Instruction data too short or argument out of range"},"#,
        r#"{"code":10,"name":"ConstraintViolation","msg":"Precondition or require constraint failed"},"#,
        r#"{"code":11,"name":"ArithmeticOverflow","msg":"Checked arithmetic overflow, underflow, or division/remainder error"},"#,
        r#"{"code":12,"name":"Revert","msg":"Explicit revert or deleted record access"},"#,
        r#"{"code":13,"name":"Unauthorized","msg":"Caller or signer authorization check failed"},"#,
        r#"{"code":14,"name":"InvalidControlFlow","msg":"Unreachable basic block"},"#,
        r#"{"code":15,"name":"InvalidArgument","msg":"Invalid argument passed to runtime helper"},"#,
        r#"{"code":16,"name":"AutomationCooldown","msg":"Automated action called before next allowed timestamp"},"#,
        r#"{"code":17,"name":"ZeroAddress","msg":"Zero address passed where non-zero is required"},"#,
        r#"{"code":18,"name":"NotInitialized","msg":"Contract is not yet initialized"},"#,
        r#"{"code":19,"name":"InvalidPda","msg":"Account key does not match derived PDA"}]"#,
    )
}

fn format_idl_account(
    name: &str,
    ty: &MirType,
    is_mut: bool,
    record_seeds: &BTreeMap<String, Vec<MirValue>>,
    auth_check: Option<&MirValue>,
) -> String {
    let (role, pda_part) = if let MirType::Record(rec_name) = ty {
        if let Some(seeds) = record_seeds.get(rec_name) {
            let s_json: Vec<String> = seeds.iter().map(format_idl_seed_json).collect();
            ("pda", format!(r#","pda":{{"seeds":[{}]}}"#, s_json.join(",")))
        } else {
            ("account", String::new())
        }
    } else {
        ("account", String::new())
    };
    let is_signer = match auth_check {
        Some(MirValue::Local(auth_name)) => auth_name == name,
        _ => false,
    } || matches!(name, "signer" | "authority");
    format!(
        r#"{{"name":"{}","type":"{}","role":"{}","isMut":{},"writable":{},"isSigner":{},"signer":{}{}}}"#,
        json_escape_idl(name),
        solana_type_name(ty),
        role,
        is_mut,
        is_mut,
        is_signer,
        is_signer,
        pda_part
    )
}

fn format_idl_events_json(events: &[zork_ir::mir::MirEvent]) -> String {
    let mut entries = Vec::with_capacity(events.len());
    for ev in events {
        let fields: Vec<String> = ev
            .params
            .iter()
            .enumerate()
            .map(|(i, (n, t))| {
                format!(
                    r#"{{"name":"{}","type":"{}","index":{}}}"#,
                    json_escape_idl(n),
                    solana_type_name(t),
                    ev.is_indexed(i)
                )
            })
            .collect();
        entries.push(format!(
            r#"{{"name":"{}","fields":[{}]}}"#,
            json_escape_idl(&ev.name),
            fields.join(",")
        ));
    }
    format!("[{}]", entries.join(","))
}

fn format_idl_errors_with_custom(custom: &[zork_ir::mir::MirError]) -> String {
    let base = idl_errors_json();
    if custom.is_empty() {
        return base.to_string();
    }
    let mut out = base.trim_end_matches(']').to_string();
    for (idx, err) in custom.iter().enumerate() {
        let code = 100 + idx;
        let msg = err.message.as_deref().unwrap_or(err.name.as_str());
        let args: Vec<String> = err
            .params
            .iter()
            .map(|(n, t)| {
                format!(
                    r#"{{"name":"{}","type":"{}"}}"#,
                    json_escape_idl(n),
                    solana_type_name(t)
                )
            })
            .collect();
        out.push_str(&format!(
            r#",{{"code":{},"name":"{}","msg":"{}","args":[{}]}}"#,
            code,
            json_escape_idl(&err.name),
            json_escape_idl(msg),
            args.join(",")
        ));
    }
    out.push(']');
    out
}

/// Fallible variant of [`emit_idl_json_from_mir`] that rejects unsupported EVM-only features
/// (such as `payable` actions and unshadowed `msg_value` reads) instead of panicking.
pub fn try_emit_idl_json_from_mir(mir: &MirModule) -> Result<String, String> {
    validate_solana_mir(mir)?;
    Ok(emit_idl_json_from_mir(mir))
}

/// Emits a Zork Solana IDL JSON document (Anchor-inspired schema with Zork's 1-byte
/// instruction discriminants matching the emitted SBF entrypoint).
pub fn emit_idl_json_from_mir(mir: &MirModule) -> String {
    validate_solana_mir(mir).unwrap_or_else(|e| panic!("{e}"));
    let mut instrs = Vec::new();
    for (idx, func) in mir.functions.iter().enumerate() {
        let mut accounts = Vec::new();
        let mut args = Vec::new();
        for (name, ty, is_mut) in &func.params {
            if matches!(ty, MirType::Record(_)) {
                accounts.push(format_idl_account(
                    name,
                    ty,
                    *is_mut,
                    &mir.record_seeds,
                    func.auth_check.as_ref(),
                ));
            } else {
                args.push(format!(
                    r#"{{"name":"{}","type":"{}"}}"#,
                    json_escape_idl(name),
                    solana_type_name(ty)
                ));
            }
        }
        let has_cpi = func_has_external_call(func);
        instrs.push(format!(
            r#"  {{"name":"{}","discriminant":{},"automated":{},"cpi":{},"accounts":[{}],"args":[{}]}}"#,
            json_escape_idl(&func.name),
            idx,
            func.automated,
            has_cpi,
            accounts.join(","),
            args.join(",")
        ));
    }
    if let Some(init) = &mir.init {
        let mut accounts = Vec::new();
        let mut args = Vec::new();
        for (name, ty, is_mut) in &init.params {
            if matches!(ty, MirType::Record(_)) {
                accounts.push(format_idl_account(
                    name,
                    ty,
                    *is_mut,
                    &mir.record_seeds,
                    init.auth_check.as_ref(),
                ));
            } else {
                args.push(format!(
                    r#"{{"name":"{}","type":"{}"}}"#,
                    json_escape_idl(name),
                    solana_type_name(ty)
                ));
            }
        }
        let has_cpi = func_has_external_call(init);
        instrs.push(format!(
            r#"  {{"name":"init","discriminant":{},"automated":false,"cpi":{},"accounts":[{}],"args":[{}]}}"#,
            mir.functions.len(),
            has_cpi,
            accounts.join(","),
            args.join(",")
        ));
    }
    let esc_name = json_escape_idl(&mir.name);
    format!(
        r#"{{"name":"{}","version":"{}","target":"sbf-solana-solana","metadata":{{"name":"{}","version":"{}","spec":"zork-0.4","discriminant":"u8"}},"instructions":[
{}
],"events":{},"errors":{}}}
"#,
        esc_name,
        mir.version,
        esc_name,
        mir.version,
        instrs.join(",\n"),
        format_idl_events_json(&mir.events),
        format_idl_errors_with_custom(&mir.errors)
    )
}
