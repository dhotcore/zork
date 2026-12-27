//! Typed SSA / Control-Flow MIR (Mid-level Intermediate Representation) for Zork.
//!
//! Both `zork-backend-evm` (Yul) and `zork-backend-solana` (LLVM IR/SBF),
//! as well as `zork-verify` (Z3 SMT-LIB2), can lower directly from `MirModule`.

use std::collections::{BTreeMap, BTreeSet};

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum MirType {
    Bool,
    Uint(u16),
    Int(u16),
    Amount { bits: u16, decimals: u8 },
    Address,
    String,
    Bytes,
    List(Box<MirType>),
    Array { elem: Box<MirType>, len: u64 },
    Map { key: Box<MirType>, value: Box<MirType> },
    Record(String),
    Unit,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct MirEvent {
    pub name: String,
    pub params: Vec<(String, MirType)>,
    pub indexed: Vec<bool>,
}

impl MirEvent {
    pub fn is_indexed(&self, idx: usize) -> bool {
        self.indexed.get(idx).copied().unwrap_or(false)
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct MirError {
    pub name: String,
    pub message: Option<String>,
    pub params: Vec<(String, MirType)>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct MirErrorRef {
    pub name: String,
    pub args: Vec<MirValue>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct MirRecord {
    pub name: String,
    pub is_resource: bool,
    pub fields: Vec<MirField>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct MirField {
    pub name: String,
    pub ty: MirType,
    pub raw_ty: String,
    pub decimals: Option<u8>,
    pub default: Option<MirExpr>,
    pub bits: Option<u16>,
    pub is_signed: bool,
    pub array_len: Option<u64>,
    pub key_ty: Option<String>,
    pub val_ty: Option<String>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct MirInvariant {
    pub name: String,
    pub condition: MirExpr,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct MirEnum {
    pub name: String,
    pub variants: Vec<String>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct MirConst {
    pub name: String,
    pub ty: MirType,
    pub raw_ty: String,
    pub value: MirExpr,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct MirRole {
    pub name: String,
    pub target: MirExpr,
}

#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub struct MirMetadata {
    pub upgradeable: Option<String>,
    pub implements: Vec<String>,
    pub records: Vec<MirRecord>,
    pub invariants: Vec<MirInvariant>,
    pub enums: Vec<MirEnum>,
    pub consts: Vec<MirConst>,
    pub roles: Vec<MirRole>,
    pub action_ensures: BTreeMap<String, Vec<MirExpr>>,
    pub action_auth: BTreeMap<String, String>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct MirModule {
    pub name: String,
    pub version: u64,
    pub events: Vec<MirEvent>,
    pub errors: Vec<MirError>,
    pub singleton_records: BTreeSet<String>,
    pub record_seeds: BTreeMap<String, Vec<MirValue>>,
    pub init: Option<MirFunction>,
    pub functions: Vec<MirFunction>,
    pub metadata: MirMetadata,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct MirFunction {
    pub name: String,
    pub is_action: bool,
    pub is_payable: bool,
    pub automated: bool,
    pub automated_interval: Option<MirValue>,
    pub automated_when: Option<MirValue>,
    pub auth_check: Option<MirValue>,
    pub params: Vec<(String, MirType, bool)>,
    pub ret_ty: MirType,
    pub blocks: Vec<MirBlock>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct MirBlock {
    pub id: usize,
    pub stmts: Vec<MirStmt>,
    pub terminator: MirTerminator,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum MirValue {
    Local(String),
    Field { base: String, field: String },
    Index { base: Box<MirValue>, index: Box<MirValue> },
    MapLiteral(Vec<(MirValue, MirValue)>),
    ArrayLiteral(Vec<MirValue>),
    Not(Box<MirValue>),
    BitNot {
        inner: Box<MirValue>,
        ty: Option<MirType>,
    },
    Binary { op: MirBinOp, lhs: Box<MirValue>, rhs: Box<MirValue> },
    Bool(bool),
    Int(String),
    Str(String),
    Caller,
    Owner,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum MirStmt {
    Require { cond: MirValue, reason: Option<String>, error: Option<MirErrorRef> },
    Assign { target: MirValue, value: MirValue },
    CheckedBinOp { dst: String, op: MirBinOp, lhs: MirValue, rhs: MirValue, ty: MirType },
    Transfer { amount: MirValue, from: MirValue, to: MirValue },
    Mint { amount: MirValue, to: MirValue },
    Burn { amount: MirValue, from: MirValue },
    Create { type_name: String },
    Destroy { target: MirValue },
    ExternalCall {
        target: String,
        args: Vec<MirValue>,
        ret_dst: Option<String>,
        eth_value: Option<MirValue>,
    },
    Emit { event_name: String, args: Vec<MirValue> },
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum MirBinOp {
    Add,
    Sub,
    Mul,
    Div,
    Rem,
    Eq,
    NotEq,
    Lt,
    LtEq,
    Gt,
    GtEq,
    And,
    Or,
    BitAnd,
    BitOr,
    BitXor,
    Shl,
    Shr,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum MirTerminator {
    Return(Option<MirValue>),
    Jump(usize),
    Branch { cond: MirValue, then_bb: usize, else_bb: usize },
    Revert(String),
    RevertError(MirErrorRef),
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum MirUnaryOp {
    Neg,
    Not,
    BitNot,
}

impl std::fmt::Display for MirUnaryOp {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            MirUnaryOp::Neg => f.write_str("-"),
            MirUnaryOp::Not => f.write_str("!"),
            MirUnaryOp::BitNot => f.write_str("~"),
        }
    }
}

impl std::fmt::Display for MirBinOp {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        let s = match self {
            MirBinOp::Add => "+",
            MirBinOp::Sub => "-",
            MirBinOp::Mul => "*",
            MirBinOp::Div => "/",
            MirBinOp::Rem => "%",
            MirBinOp::Eq => "==",
            MirBinOp::NotEq => "!=",
            MirBinOp::Lt => "<",
            MirBinOp::LtEq => "<=",
            MirBinOp::Gt => ">",
            MirBinOp::GtEq => ">=",
            MirBinOp::And => "&&",
            MirBinOp::Or => "||",
            MirBinOp::BitAnd => "&",
            MirBinOp::BitOr => "|",
            MirBinOp::BitXor => "^",
            MirBinOp::Shl => "<<",
            MirBinOp::Shr => ">>",
        };
        f.write_str(s)
    }
}

/// Typed expression AST stored in `MirMetadata` (invariants, `ensures`, consts, roles, defaults)
/// so verifiers consume structured expressions directly without re-parsing clause strings.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum MirExpr {
    Int(String),
    Decimal(String),
    Bool(bool),
    Str(String),
    Ident(String),
    FieldAccess {
        base: Box<MirExpr>,
        field: String,
    },
    Index {
        base: Box<MirExpr>,
        index: Box<MirExpr>,
    },
    Call {
        name: String,
        args: Vec<MirExpr>,
    },
    Old(Box<MirExpr>),
    Unary {
        op: MirUnaryOp,
        expr: Box<MirExpr>,
    },
    Binary {
        op: MirBinOp,
        left: Box<MirExpr>,
        right: Box<MirExpr>,
    },
    DictLiteral(Vec<(MirExpr, MirExpr)>),
}

impl std::fmt::Display for MirExpr {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            MirExpr::Int(n) | MirExpr::Decimal(n) | MirExpr::Ident(n) => f.write_str(n),
            MirExpr::Bool(b) => write!(f, "{b}"),
            MirExpr::Str(s) => write!(f, "{s:?}"),
            MirExpr::FieldAccess { base, field } => write!(f, "{base}.{field}"),
            MirExpr::Index { base, index } => write!(f, "{base}[{index}]"),
            MirExpr::Call { name, args } => {
                write!(f, "{name}(")?;
                for (i, a) in args.iter().enumerate() {
                    if i > 0 {
                        f.write_str(", ")?;
                    }
                    write!(f, "{a}")?;
                }
                f.write_str(")")
            }
            MirExpr::Old(inner) => write!(f, "old({inner})"),
            MirExpr::Unary { op, expr } => write!(f, "{op}{expr}"),
            MirExpr::Binary { op, left, right } => write!(f, "({left} {op} {right})"),
            MirExpr::DictLiteral(entries) => {
                f.write_str("{")?;
                for (i, (k, v)) in entries.iter().enumerate() {
                    if i > 0 {
                        f.write_str(", ")?;
                    }
                    write!(f, "{k}: {v}")?;
                }
                f.write_str("}")
            }
        }
    }
}

/// Converts a hexadecimal integer literal (with optional typed suffix like `u8`/`i32`) into a base-10 string.
pub fn hex_to_decimal_string(raw: &str) -> Option<String> {
    let (body, suffix) = split_int_suffix(raw);
    if let Some(suf) = suffix {
        int_suffix_to_mir_type(suf)?;
    }
    let hex = body
        .strip_prefix("0x")
        .or_else(|| body.strip_prefix("0X"))?;
    let clean: String = hex.chars().filter(|&c| c != '_').collect();
    if clean.is_empty() {
        return None;
    }
    let mut digits: Vec<u8> = vec![0];
    for ch in clean.chars() {
        let nibble = ch.to_digit(16)?;
        let mut carry = nibble;
        for d in &mut digits {
            let v = (*d as u32) * 16 + carry;
            *d = (v % 10) as u8;
            carry = v / 10;
        }
        while carry > 0 {
            digits.push((carry % 10) as u8);
            carry /= 10;
        }
    }
    let s: String = digits.into_iter().rev().map(|d| (b'0' + d) as char).collect();
    Some(s)
}

/// Splits an optional typed integer suffix (`u8`..`u256`, `i8`..`i256`) from an integer literal.
/// Returns `(digits_part, Some(suffix))` when a recognized suffix is present, or `(trimmed, None)`.
pub fn split_int_suffix(s: &str) -> (&str, Option<&str>) {
    let trimmed = s.trim();
    const SUFFIXES: &[&str] = &[
        "u128", "u256", "i128", "i256", "u16", "u32", "u64", "i16", "i32", "i64", "u8", "i8",
    ];
    for &suffix in SUFFIXES {
        if let Some(digits) = trimmed.strip_suffix(suffix) {
            if !digits.is_empty() && digits != "-" && !digits.eq_ignore_ascii_case("0x") && !digits.eq_ignore_ascii_case("-0x") {
                return (digits, Some(suffix));
            }
        }
    }
    (trimmed, None)
}

/// Maps a typed integer literal suffix (`u8`..`u256`, `i8`..`i256`) to its corresponding `MirType`.
pub fn int_suffix_to_mir_type(suffix: &str) -> Option<MirType> {
    Some(match suffix {
        "u8" => MirType::Uint(8),
        "u16" => MirType::Uint(16),
        "u32" => MirType::Uint(32),
        "u64" => MirType::Uint(64),
        "u128" => MirType::Uint(128),
        "u256" => MirType::Uint(256),
        "i8" => MirType::Int(8),
        "i16" => MirType::Int(16),
        "i32" => MirType::Int(32),
        "i64" => MirType::Int(64),
        "i128" => MirType::Int(128),
        "i256" => MirType::Int(256),
        _ => return None,
    })
}
