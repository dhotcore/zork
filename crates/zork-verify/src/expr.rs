//! Expression AST re-exports, integer constant utilities, and MIR-to-expression conversion for Zork SMT encoding.

use std::collections::BTreeSet;

pub use zork_ir::mir::{
    hex_to_decimal_string, MirBinOp as BinOp, MirExpr as ExprAst, MirUnaryOp as UnaryOp,
};

#[cfg(test)]
#[derive(Debug, Clone, PartialEq, Eq)]
enum Tok {
    Ident(String),
    Int(String),
    Str(String),
    Bool(bool),
    LParen,
    RParen,
    LBracket,
    RBracket,
    LBrace,
    RBrace,
    Comma,
    Colon,
    Dot,
    Op(String),
}

pub fn pow2_decimal(bits: u16) -> String {
    let mut digits: Vec<u8> = vec![1];
    for _ in 0..bits {
        let mut carry = 0u16;
        for d in &mut digits {
            let v = (*d as u16) * 2 + carry;
            *d = (v % 10) as u8;
            carry = v / 10;
        }
        while carry > 0 {
            digits.push((carry % 10) as u8);
            carry /= 10;
        }
    }
    digits.into_iter().rev().map(|d| (b'0' + d) as char).collect()
}

pub fn parse_smt_int_const(smt: &str) -> Option<i128> {
    let s = smt.trim();
    if let Ok(v) = s.parse::<i128>() {
        return Some(v);
    }
    if let Some(inner) = s.strip_prefix("(- ").and_then(|x| x.strip_suffix(')')) {
        if let Ok(v) = inner.trim().parse::<i128>() {
            return v.checked_neg();
        }
    }
    None
}

pub fn is_smt_nonzero_int_const(smt: &str) -> bool {
    let s = smt.trim();
    if s.chars().all(|c| c.is_ascii_digit()) && !s.is_empty() {
        return s.chars().any(|c| c != '0');
    }
    if let Some(inner) = s.strip_prefix("(- ").and_then(|x| x.strip_suffix(')')) {
        let inner = inner.trim();
        return inner.chars().all(|c| c.is_ascii_digit())
            && !inner.is_empty()
            && inner.chars().any(|c| c != '0');
    }
    false
}

pub fn is_smt_int_const(smt: &str) -> bool {
    let s = smt.trim();
    if !s.is_empty() && s.chars().all(|c| c.is_ascii_digit()) {
        return true;
    }
    if let Some(inner) = s.strip_prefix("(- ").and_then(|x| x.strip_suffix(')')) {
        let inner = inner.trim();
        return !inner.is_empty() && inner.chars().all(|c| c.is_ascii_digit());
    }
    false
}

#[cfg(test)]
fn tokenize(src: &str) -> Option<Vec<Tok>> {
    let bytes = src.as_bytes();
    let mut i = 0usize;
    let mut toks = Vec::new();
    while i < bytes.len() {
        let b = bytes[i];
        if b.is_ascii_whitespace() {
            i += 1;
            continue;
        }
        match b {
            b'(' => {
                toks.push(Tok::LParen);
                i += 1;
                continue;
            }
            b')' => {
                toks.push(Tok::RParen);
                i += 1;
                continue;
            }
            b'[' => {
                toks.push(Tok::LBracket);
                i += 1;
                continue;
            }
            b']' => {
                toks.push(Tok::RBracket);
                i += 1;
                continue;
            }
            b'{' => {
                toks.push(Tok::LBrace);
                i += 1;
                continue;
            }
            b'}' => {
                toks.push(Tok::RBrace);
                i += 1;
                continue;
            }
            b',' => {
                toks.push(Tok::Comma);
                i += 1;
                continue;
            }
            b':' => {
                toks.push(Tok::Colon);
                i += 1;
                continue;
            }
            b'.' => {
                toks.push(Tok::Dot);
                i += 1;
                continue;
            }
            b'"' => {
                i += 1;
                let mut val = String::new();
                while i < bytes.len() && bytes[i] != b'"' {
                    if bytes[i] == b'\\' && i + 1 < bytes.len() {
                        i += 1;
                        let ch = match bytes[i] {
                            b'n' => '\n',
                            b'r' => '\r',
                            b't' => '\t',
                            b'0' => '\0',
                            other => other as char,
                        };
                        val.push(ch);
                        i += 1;
                    } else {
                        let rest = &src[i..];
                        let ch = rest.chars().next()?;
                        val.push(ch);
                        i += ch.len_utf8();
                    }
                }
                if i >= bytes.len() || bytes[i] != b'"' {
                    return None;
                }
                i += 1;
                toks.push(Tok::Str(val));
                continue;
            }
            _ => {}
        }
        if i + 1 < bytes.len() {
            let two = &src[i..i + 2];
            if matches!(two, ">=" | "<=" | "==" | "!=" | "&&" | "||" | "<<" | ">>") {
                toks.push(Tok::Op(two.to_string()));
                i += 2;
                continue;
            }
        }
        if matches!(b, b'>' | b'<' | b'+' | b'-' | b'*' | b'/' | b'%' | b'!' | b'&' | b'|' | b'^' | b'~') {
            toks.push(Tok::Op((b as char).to_string()));
            i += 1;
            continue;
        }
        if b.is_ascii_digit() {
            if b == b'0' && i + 1 < bytes.len() && (bytes[i + 1] == b'x' || bytes[i + 1] == b'X') {
                let start = i;
                i += 2;
                let digits_start = i;
                while i < bytes.len() && (bytes[i].is_ascii_hexdigit() || bytes[i] == b'_') {
                    i += 1;
                }
                let num_end = i;
                if i < bytes.len() && (bytes[i] == b'u' || bytes[i] == b'i') {
                    if !src[digits_start..num_end].bytes().any(|c| c.is_ascii_hexdigit()) {
                        return None;
                    }
                    let suffix_start = i;
                    while i < bytes.len() && (bytes[i].is_ascii_alphanumeric() || bytes[i] == b'_') {
                        i += 1;
                    }
                    zork_ir::mir::int_suffix_to_mir_type(&src[suffix_start..i])?;
                }
                let dec = hex_to_decimal_string(&src[start..num_end])?;
                toks.push(Tok::Int(dec));
                continue;
            }
            let start = i;
            while i < bytes.len() && (bytes[i].is_ascii_digit() || bytes[i] == b'_') {
                i += 1;
            }
            // Reject decimal float literals like 1.5 for integer SMT encoding
            if i < bytes.len() && bytes[i] == b'.' && i + 1 < bytes.len() && bytes[i + 1].is_ascii_digit() {
                return None;
            }
            let num_end = i;
            if i < bytes.len() && (bytes[i] == b'u' || bytes[i] == b'i') {
                let suffix_start = i;
                while i < bytes.len() && (bytes[i].is_ascii_alphanumeric() || bytes[i] == b'_') {
                    i += 1;
                }
                zork_ir::mir::int_suffix_to_mir_type(&src[suffix_start..i])?;
            }
            toks.push(Tok::Int(src[start..num_end].replace('_', "")));
            continue;
        }
        if b.is_ascii_alphabetic() || b == b'_' {
            let start = i;
            while i < bytes.len() && (bytes[i].is_ascii_alphanumeric() || bytes[i] == b'_') {
                i += 1;
            }
            let word = &src[start..i];
            match word {
                "true" => toks.push(Tok::Bool(true)),
                "false" => toks.push(Tok::Bool(false)),
                "and" => toks.push(Tok::Op("&&".to_string())),
                "or" => toks.push(Tok::Op("||".to_string())),
                "not" => toks.push(Tok::Op("!".to_string())),
                _ => toks.push(Tok::Ident(word.to_string())),
            }
            continue;
        }
        return None;
    }
    Some(toks)
}

#[cfg(test)]
struct Parser<'a> {
    toks: &'a [Tok],
    pos: usize,
}

#[cfg(test)]
impl<'a> Parser<'a> {
    fn peek(&self) -> Option<&'a Tok> {
        self.toks.get(self.pos)
    }

    fn next(&mut self) -> Option<&'a Tok> {
        let t = self.toks.get(self.pos);
        if t.is_some() {
            self.pos += 1;
        }
        t
    }

    fn parse_or(&mut self) -> Option<ExprAst> {
        let mut lhs = self.parse_and()?;
        while matches!(self.peek(), Some(Tok::Op(op)) if op == "||") {
            self.next();
            let rhs = self.parse_and()?;
            lhs = ExprAst::Binary {
                op: BinOp::Or,
                left: Box::new(lhs),
                right: Box::new(rhs),
            };
        }
        Some(lhs)
    }

    fn parse_and(&mut self) -> Option<ExprAst> {
        let mut lhs = self.parse_not()?;
        while matches!(self.peek(), Some(Tok::Op(op)) if op == "&&") {
            self.next();
            let rhs = self.parse_not()?;
            lhs = ExprAst::Binary {
                op: BinOp::And,
                left: Box::new(lhs),
                right: Box::new(rhs),
            };
        }
        Some(lhs)
    }

    fn parse_not(&mut self) -> Option<ExprAst> {
        if matches!(self.peek(), Some(Tok::Op(op)) if op == "!") {
            self.next();
            let inner = self.parse_not()?;
            return Some(ExprAst::Unary {
                op: UnaryOp::Not,
                expr: Box::new(inner),
            });
        }
        self.parse_cmp()
    }

    fn parse_cmp(&mut self) -> Option<ExprAst> {
        let lhs = self.parse_bitor()?;
        if let Some(Tok::Op(op)) = self.peek() {
            let cmp = match op.as_str() {
                "==" => BinOp::Eq,
                "!=" => BinOp::NotEq,
                "<" => BinOp::Lt,
                "<=" => BinOp::LtEq,
                ">" => BinOp::Gt,
                ">=" => BinOp::GtEq,
                _ => return Some(lhs),
            };
            self.next();
            let rhs = self.parse_bitor()?;
            return Some(ExprAst::Binary {
                op: cmp,
                left: Box::new(lhs),
                right: Box::new(rhs),
            });
        }
        Some(lhs)
    }

    fn parse_bitor(&mut self) -> Option<ExprAst> {
        let mut lhs = self.parse_bitxor()?;
        while matches!(self.peek(), Some(Tok::Op(op)) if op == "|") {
            self.next();
            let rhs = self.parse_bitxor()?;
            lhs = ExprAst::Binary {
                op: BinOp::BitOr,
                left: Box::new(lhs),
                right: Box::new(rhs),
            };
        }
        Some(lhs)
    }

    fn parse_bitxor(&mut self) -> Option<ExprAst> {
        let mut lhs = self.parse_bitand()?;
        while matches!(self.peek(), Some(Tok::Op(op)) if op == "^") {
            self.next();
            let rhs = self.parse_bitand()?;
            lhs = ExprAst::Binary {
                op: BinOp::BitXor,
                left: Box::new(lhs),
                right: Box::new(rhs),
            };
        }
        Some(lhs)
    }

    fn parse_bitand(&mut self) -> Option<ExprAst> {
        let mut lhs = self.parse_shift()?;
        while matches!(self.peek(), Some(Tok::Op(op)) if op == "&") {
            self.next();
            let rhs = self.parse_shift()?;
            lhs = ExprAst::Binary {
                op: BinOp::BitAnd,
                left: Box::new(lhs),
                right: Box::new(rhs),
            };
        }
        Some(lhs)
    }

    fn parse_shift(&mut self) -> Option<ExprAst> {
        let mut lhs = self.parse_add()?;
        while let Some(Tok::Op(op)) = self.peek() {
            let bin = match op.as_str() {
                "<<" => BinOp::Shl,
                ">>" => BinOp::Shr,
                _ => break,
            };
            self.next();
            let rhs = self.parse_add()?;
            lhs = ExprAst::Binary {
                op: bin,
                left: Box::new(lhs),
                right: Box::new(rhs),
            };
        }
        Some(lhs)
    }

    fn parse_add(&mut self) -> Option<ExprAst> {
        let mut lhs = self.parse_mul()?;
        while let Some(Tok::Op(op)) = self.peek() {
            let bin = match op.as_str() {
                "+" => BinOp::Add,
                "-" => BinOp::Sub,
                _ => break,
            };
            self.next();
            let rhs = self.parse_mul()?;
            lhs = ExprAst::Binary {
                op: bin,
                left: Box::new(lhs),
                right: Box::new(rhs),
            };
        }
        Some(lhs)
    }

    fn parse_mul(&mut self) -> Option<ExprAst> {
        let mut lhs = self.parse_unary()?;
        while let Some(Tok::Op(op)) = self.peek() {
            let bin = match op.as_str() {
                "*" => BinOp::Mul,
                "/" => BinOp::Div,
                "%" => BinOp::Rem,
                _ => break,
            };
            self.next();
            let rhs = self.parse_unary()?;
            lhs = ExprAst::Binary {
                op: bin,
                left: Box::new(lhs),
                right: Box::new(rhs),
            };
        }
        Some(lhs)
    }

    fn parse_unary(&mut self) -> Option<ExprAst> {
        if let Some(Tok::Op(op)) = self.peek() {
            if op == "-" {
                self.next();
                let inner = self.parse_unary()?;
                return Some(ExprAst::Unary {
                    op: UnaryOp::Neg,
                    expr: Box::new(inner),
                });
            }
            if op == "!" {
                self.next();
                let inner = self.parse_unary()?;
                return Some(ExprAst::Unary {
                    op: UnaryOp::Not,
                    expr: Box::new(inner),
                });
            }
            if op == "~" {
                self.next();
                let inner = self.parse_unary()?;
                return Some(ExprAst::Unary {
                    op: UnaryOp::BitNot,
                    expr: Box::new(inner),
                });
            }
        }
        self.parse_postfix()
    }

    fn parse_postfix(&mut self) -> Option<ExprAst> {
        let mut expr = self.parse_atom()?;
        loop {
            match self.peek() {
                Some(Tok::Dot) => {
                    self.next();
                    let Tok::Ident(field) = self.next()? else {
                        return None;
                    };
                    expr = ExprAst::FieldAccess {
                        base: Box::new(expr),
                        field: field.clone(),
                    };
                }
                Some(Tok::LBracket) => {
                    self.next();
                    let index = self.parse_or()?;
                    if !matches!(self.next(), Some(Tok::RBracket)) {
                        return None;
                    }
                    expr = ExprAst::Index {
                        base: Box::new(expr),
                        index: Box::new(index),
                    };
                }
                _ => break,
            }
        }
        Some(expr)
    }

    fn parse_atom(&mut self) -> Option<ExprAst> {
        match self.next()? {
            Tok::Int(n) => Some(ExprAst::Int(n.clone())),
            Tok::Bool(b) => Some(ExprAst::Bool(*b)),
            Tok::Str(s) => Some(ExprAst::Str(s.clone())),
            Tok::Ident(name) => {
                if matches!(self.peek(), Some(Tok::LParen)) {
                    self.next();
                    let mut args = Vec::new();
                    if !matches!(self.peek(), Some(Tok::RParen)) {
                        loop {
                            args.push(self.parse_or()?);
                            if matches!(self.peek(), Some(Tok::Comma)) {
                                self.next();
                                if matches!(self.peek(), Some(Tok::RParen)) {
                                    break;
                                }
                            } else {
                                break;
                            }
                        }
                    }
                    if !matches!(self.next(), Some(Tok::RParen)) {
                        return None;
                    }
                    if name == "old" && args.len() == 1 {
                        return Some(ExprAst::Old(Box::new(args.remove(0))));
                    }
                    Some(ExprAst::Call {
                        name: name.clone(),
                        args,
                    })
                } else {
                    Some(ExprAst::Ident(name.clone()))
                }
            }
            Tok::LParen => {
                let inner = self.parse_or()?;
                if !matches!(self.next(), Some(Tok::RParen)) {
                    return None;
                }
                Some(inner)
            }
            Tok::LBrace => {
                let mut entries = Vec::new();
                if !matches!(self.peek(), Some(Tok::RBrace)) {
                    loop {
                        let k = self.parse_or()?;
                        if !matches!(self.next(), Some(Tok::Colon)) {
                            return None;
                        }
                        let v = self.parse_or()?;
                        entries.push((k, v));
                        if matches!(self.peek(), Some(Tok::Comma)) {
                            self.next();
                            if matches!(self.peek(), Some(Tok::RBrace)) {
                                break;
                            }
                        } else {
                            break;
                        }
                    }
                }
                if !matches!(self.next(), Some(Tok::RBrace)) {
                    return None;
                }
                Some(ExprAst::DictLiteral(entries))
            }
            _ => None,
        }
    }
}

#[cfg(test)]
pub fn parse_expr(src: &str) -> Option<ExprAst> {
    let toks = tokenize(src)?;
    if toks.is_empty() {
        return None;
    }
    let mut p = Parser { toks: &toks, pos: 0 };
    let ast = p.parse_or()?;
    if p.pos != toks.len() {
        return None;
    }
    Some(ast)
}

/// Flattens `a.b.c` into `"a.b.c"` when the chain is purely `Ident` + `FieldAccess`.
pub fn as_dotted_name(ast: &ExprAst) -> Option<String> {
    match ast {
        ExprAst::Ident(s) => Some(s.clone()),
        ExprAst::FieldAccess { base, field } => {
            let b = as_dotted_name(base)?;
            Some(format!("{b}.{field}"))
        }
        _ => None,
    }
}

/// Extracts `(root_expr, [index_1, index_2, ...])` for assignment targets like `ledger.matrix[u][i]`.
pub fn split_index_chain(ast: &ExprAst) -> (&ExprAst, Vec<&ExprAst>) {
    let mut indices = Vec::new();
    let mut cur = ast;
    while let ExprAst::Index { base, index } = cur {
        indices.push(index.as_ref());
        cur = base.as_ref();
    }
    indices.reverse();
    (cur, indices)
}

pub fn collect_free_index_idents(ast: &ExprAst, known_non_index: &BTreeSet<String>, out: &mut BTreeSet<String>) {
    match ast {
        ExprAst::Index { base, index } => {
            collect_free_index_idents(base, known_non_index, out);
            collect_idents_in_index(index, known_non_index, out);
        }
        ExprAst::FieldAccess { base, .. } | ExprAst::Old(base) | ExprAst::Unary { expr: base, .. } => {
            collect_free_index_idents(base, known_non_index, out);
        }
        ExprAst::Call { args, .. } => {
            for a in args {
                collect_free_index_idents(a, known_non_index, out);
            }
        }
        ExprAst::Binary { left, right, .. } => {
            collect_free_index_idents(left, known_non_index, out);
            collect_free_index_idents(right, known_non_index, out);
        }
        ExprAst::DictLiteral(entries) => {
            for (k, v) in entries {
                collect_free_index_idents(k, known_non_index, out);
                collect_free_index_idents(v, known_non_index, out);
            }
        }
        _ => {}
    }
}

fn collect_idents_in_index(ast: &ExprAst, known_non_index: &BTreeSet<String>, out: &mut BTreeSet<String>) {
    match ast {
        ExprAst::Ident(name) => {
            if !known_non_index.contains(name) {
                out.insert(name.clone());
            }
        }
        ExprAst::FieldAccess { .. } => {}
        ExprAst::Index { base, index } => {
            collect_idents_in_index(base, known_non_index, out);
            collect_idents_in_index(index, known_non_index, out);
        }
        ExprAst::Binary { left, right, .. } => {
            collect_idents_in_index(left, known_non_index, out);
            collect_idents_in_index(right, known_non_index, out);
        }
        ExprAst::Unary { expr, .. } | ExprAst::Old(expr) => {
            collect_idents_in_index(expr, known_non_index, out);
        }
        ExprAst::Call { args, .. } => {
            for a in args {
                collect_idents_in_index(a, known_non_index, out);
            }
        }
        _ => {}
    }
}

/// Converts a typed `MirValue` directly into `ExprAst` without string re-parsing.
pub fn from_mir_value(v: &zork_ir::mir::MirValue) -> ExprAst {
    use zork_ir::mir::{split_int_suffix, MirValue};
    match v {
        MirValue::Local(name) => ExprAst::Ident(name.clone()),
        MirValue::Field { base, field } => ExprAst::FieldAccess {
            base: Box::new(ExprAst::Ident(base.clone())),
            field: field.clone(),
        },
        MirValue::Index { base, index } => ExprAst::Index {
            base: Box::new(from_mir_value(base)),
            index: Box::new(from_mir_value(index)),
        },
        MirValue::MapLiteral(entries) => ExprAst::DictLiteral(
            entries
                .iter()
                .map(|(k, val)| (from_mir_value(k), from_mir_value(val)))
                .collect(),
        ),
        MirValue::ArrayLiteral(items) => ExprAst::DictLiteral(
            items
                .iter()
                .enumerate()
                .map(|(i, val)| (ExprAst::Int(i.to_string()), from_mir_value(val)))
                .collect(),
        ),
        MirValue::Not(inner) => ExprAst::Unary {
            op: UnaryOp::Not,
            expr: Box::new(from_mir_value(inner)),
        },
        MirValue::BitNot { inner, .. } => ExprAst::Unary {
            op: UnaryOp::BitNot,
            expr: Box::new(from_mir_value(inner)),
        },
        MirValue::Binary { op, lhs, rhs } => ExprAst::Binary {
            op: *op,
            left: Box::new(from_mir_value(lhs)),
            right: Box::new(from_mir_value(rhs)),
        },
        MirValue::Bool(b) => ExprAst::Bool(*b),
        MirValue::Int(raw) => {
            let (digits, _) = split_int_suffix(raw);
            let (neg, mag) = match digits.strip_prefix('-') {
                Some(rest) => (true, rest),
                None => (false, digits),
            };
            let normalized = hex_to_decimal_string(mag).unwrap_or_else(|| mag.replace('_', ""));
            if neg {
                ExprAst::Unary {
                    op: UnaryOp::Neg,
                    expr: Box::new(ExprAst::Int(normalized)),
                }
            } else {
                ExprAst::Int(normalized)
            }
        }
        MirValue::Str(s) => ExprAst::Str(s.clone()),
        MirValue::Caller => ExprAst::Ident("caller".to_string()),
        MirValue::Owner => ExprAst::Ident("owner".to_string()),
    }
}
