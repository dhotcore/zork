<p align="center">
  <img src="assets/zork-logo.svg" alt="Zork Logo" width="84" height="84" />
</p>

# Zork Language — Complete Specification & EBNF Grammar (v0.4.10)

## Design Philosophy
**Zork** is a flat, declarative, safety-first smart contract language designed to replace **Solidity** (EVM) and **Anchor/Rust** (Solana), compiling from a single typed Control-Flow MIR (`MirModule`, with typed `MirExpr` `MirMetadata` — `ZirModule` retired in `v0.4.9`) directly to:
- **EVM**: Pure-Rust native bytecode assembler (`.bin`, Shanghai/Cancun/Osaka, zero `solc` required) + auditable strict Yul (`.yul`) + Keccak-256 `.abi.json` (with `singleton entity`, explicit `payable` + `msg_value`, structured custom `error` encoding with `keccak256` 4-byte selector + ABI args, `validate_evm_mir`, real `ExternalCall` return binding & ETH forwarding, dynamic `String`/`Bytes`, `indexed` event topics, and Chainlink `checkUpkeep(bytes checkData)` / `performUpkeep(bytes)`).
- **Solana**: Modular backend (`lib.rs`, `idl.rs`, `type_info.rs`, `ir_ll.rs`, `rust_sbf.rs`) emitting standalone `sbf-solana-solana` LLVM IR (`.ll` → SBPF v3 `.so` via `--emit-sbf`, 0 undefined symbols) + zero-dependency `no_std` Rust SBF crate (`.rs`) + Anchor-compatible `.idl.json` (Anchor-idiomatic 0-byte `ix_data` for entity/singleton record params matching `"args": []`, 32-byte native `Pubkey` wire ABI, Anchor/Borsh `String`/`Bytes`, `Map<_, String/Bytes>`, typed PDA seeds up to 32-byte LE, `Emit` logs incl. UTF-8, structured custom error codes `100 + idx`, Anchor IDL `events`/`errors`/`isSigner`, `MAX_ACCOUNTS = 16`, and `sol_invoke_signed_c` CPI helpers).

## Safety & Diagnostic Codes (`E0001`–`E0309`, `W0201`–`W0302`)
- `E0001`–`E0006`: 2-space indent, no tabs, no `!` (use `not`), closed strings, valid hex literals & typed integer suffixes.
- `E0100`: Parse error.
- `E0201`: Missing mandatory `by` auth clause.
- `E0202`: CEI / reentrancy violation.
- `E0203`: Double `destroy` of linear resource.
- `E0204`: `Amount<T, decimals: N>` unit mismatch.
- `E0205`: Invalid assignment target or mutating non-`mut` parameter / immutable `let` or `for` loop variable.
- `E0206`: Impure `view` function (including impure helper calls).
- `E0207`: Division/modulo by zero literal.
- `E0208`: Self-transfer / double-spend hazard.
- `E0209`: `mint` / `burn` / `destroy` under `by anyone` (including interprocedural helper calls).
- `E0210`: Opt-in warning (`--warn-zero-transfer`, LSP severity `2`) for unguarded zero-amount transfers.
- `E0211`–`E0215`: `Dict`/`Map` type checks and `match` unknown-variant error (`E0215`).
- `E0216`–`E0219`: Bounded `for` loops, duplicate declarations, `emits` arity, `implements` interface conformance.
- `E0220`: Duplicate parameters of the same `singleton entity` in one function.
- `E0221`: Out-of-range or negative-unsigned typed integer literal (e.g., `300u8`, `-1u8`, `128i8`).
- `E0222`: Decimal literal is not supported; use scaled integer units with `Amount<T, decimals: N>`.
- `E0223`: `old(...)` is only allowed inside `ensures` clauses.
- `E0224`: Unsupported expression in lowering or declaration clause (no silent fallback).
- `E0225`: Cannot attach `value` to a local helper call.
- `E0226`: Recursive helper cycle or helper inline depth limit (`8`) exceeded.
- `E0309`: More than 3 `indexed` parameters on an event.
- `W0201` (warning): `upgradeable by` is recorded as metadata only (proxy upgrade codegen is not yet emitted).
- `W0202` (warning): `@attr(...)` decorator is recorded as metadata only and is not applied by backends.
- `W0203` (warning): `automated` `when` condition references a non-singleton record parameter (EVM `checkUpkeep` only checks the interval).
- `W0301` / `W0302` (LSP warnings): Backend pre-validation diagnostics from `validate_evm_mir` / `validate_solana_mir`.

## Aliases & State Modeling
- **`Dict<K, V>` and `Map<K, V>`** are exact aliases for the same mapping type (including `Map<_, String>` / `Map<_, Bytes>` and nested mappings). `Dict<K, V>` is the idiomatic spelling used across most examples.
- **`singleton entity` vs keyed `entity`**: Use `singleton entity` for Solidity-style single-instance global storage (omits `bytes32` record IDs from EVM ABIs/selectors; e.g. `std/token.zork`, `std/erc20.zork`, `examples/token.zork`, `examples/production/prod_token.zork`, `examples/token_suite/token.zork`, `examples/token_suite/modules/erc20_standard.zork`). Standard keyed `entity` records expose `bytes32` record handles on EVM.

## Typed Integer Literals & Suffixes
- Supported suffixes: `u8`, `u16`, `u32`, `u64`, `u128`, `u256`, `i8`, `i16`, `i32`, `i64`, `i128`, `i256`.
- Forms: decimal (`42u64`, `1_000u64`), hex (`0xffu8`), signed negative (`-5i32`, `-128i8`, `-1i256`).
- Empty hex digits before a suffix (`0xu8`, `0Xu64`, `0x_u8`) are rejected (`E0006`).
- Out-of-range magnitudes and negative unsigned literals are rejected at compile time (`E0221`).
- In Solana PDA `seed [...]`, each integer literal serializes as little-endian bytes of its exact width (`u8`=1B .. `u128`=16B, `u256`/`i256`=32B LE matching `MAX_SEED_LEN = 32`).

## Standard Library (`std/`, Embedded in `zork-syntax`)
- `access`, `autopay`, `dao`, `erc20`, `erc721`, `escrow`, `math`, `multisig`, `ownable`, `pausable`, `reentrancy`, `solana`, `timelock`, `token`, `vesting` (see [`std/README.md`](std/README.md)).

## Operator Precedence (Low → High)
1. `or`
2. `and`
3. `==`, `!=`, `<`, `<=`, `>`, `>=`
4. `|` (bitwise OR)
5. `^` (bitwise XOR)
6. `&` (bitwise AND)
7. `<<`, `>>` (bit shifts)
8. `+`, `-` (`safeAdd` / `safeSub` / `safeSAdd` / `safeSSub`)
9. `*`, `/`, `%` (`safeMul` / `safeDiv` / `safeMod` / `safeSMul` / `safeSDiv` / `safeSMod`)
10. `not`, `~`, unary `-`
11. `.field`, `[index]`, `fn(...)`, `old(...)`, `Enum::Variant`, `[...]`, `(...)`

## Full EBNF Grammar
```ebnf
program        ::= { import_decl } { top_decl } EOF
import_decl    ::= "import" module_path [ "::" "{" ident_list "}" ] NEWLINE
contract_decl  ::= "contract" IDENT [ "implements" type_list ] NEWLINE
                   INDENT { contract_item } DEDENT
entity_decl    ::= [ "singleton" ] "entity" IDENT NEWLINE
                   INDENT [ "seed" "[" expr_list "]" NEWLINE ] { field_decl } DEDENT
event_decl     ::= "event" IDENT "(" [ event_param_list ] ")" NEWLINE
event_param    ::= IDENT ":" [ "indexed" ] type_expr
init_decl      ::= "init" "(" [ param_list ] ")" NEWLINE
                   INDENT { req_clause } does_block { ensure_clause } DEDENT
action_decl    ::= { attr_line } [ "payable" ] "action" IDENT "(" [ param_list ] ")" [ "->" type_expr ] NEWLINE
                   INDENT by_clause [ auto_clause ] { req_clause } does_block { ensure_clause } { emit_clause } DEDENT
by_clause      ::= "by" ( "caller" | "anyone" | "owner" | expr ) NEWLINE
auto_clause    ::= "automated" "every" expr [ "when" expr ] NEWLINE
req_clause     ::= "requires" expr [ "else" expr ] NEWLINE
ensure_clause  ::= "ensures" expr NEWLINE
emit_clause    ::= "emits" IDENT "(" [ expr_list ] ")" NEWLINE
does_block     ::= "does" NEWLINE stmt_block
match_stmt     ::= "match" expr NEWLINE INDENT { pattern "->" ( stmt | NEWLINE stmt_block ) } DEDENT
stmt_block     ::= INDENT { stmt } DEDENT
```

> **Note on `payable` & `msg_value`**: Actions are **non-payable by default** (reverting on non-zero `callvalue()`). Add explicit `payable` before `action` to accept ETH on EVM and read `msg_value`. On Solana, `payable` / unshadowed `msg_value` is rejected at compile time (and `zorkc build --target all` pre-validates Solana before writing any EVM artifacts).
