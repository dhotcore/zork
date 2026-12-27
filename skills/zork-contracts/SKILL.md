---
name: zork-contracts
description: Write, check, Z3-verify, compile, deploy, and audit smart contracts in the Zork language for both EVM (Yul/solc bytecode) and Solana (SBF/LLVM IR). Use whenever the user asks to create, edit, test, or review a .zork contract.
---

# Zork Smart Contract Language — Complete Agent Reference (v0.4.10)

Zork is a flat, 2-space-indented, declarative, safety-first smart contract language that replaces Solidity (EVM) and Anchor/Rust (Solana). Every contract compiles through a single typed Control-Flow MIR (`MirModule` with typed `MirExpr` `MirMetadata`; `ZirModule` retired in `v0.4.9`) to:

- **EVM**: Pure-Rust Shanghai/Cancun/Osaka bytecode assembler (`.bin`, zero `solc` dependency, optional EIP-1153 `TLOAD`/`TSTORE` guard, gas opts) + strict auditable Yul (`.yul`) + Ethereum Keccak-256 `.abi.json` (MetaMask-ready `singleton entity`, explicit `payable` + `msg_value`, structured custom `error` encoding with `keccak256` 4-byte selector + ABI args, `validate_evm_mir`, real `ExternalCall` `CALL`/`STATICCALL` with return binding & ETH forwarding, `indexed` event topics, dynamic `String`/`Bytes` storage/returns/events, and Chainlink `checkUpkeep(bytes checkData)` / `performUpkeep(bytes)`).
- **Solana**: Modular backend (`lib.rs`, `idl.rs`, `type_info.rs`, `ir_ll.rs`, `rust_sbf.rs`) emitting `sbf-solana-solana` LLVM IR (`.ll`) + Anchor-compatible `.idl.json` (`events`, `errors`, `isSigner`, exact error codes `1`–`19`, `"args": []` for entity/singleton record params) + native SBPF v3 `no_std` Rust crate (`.rs`) and `--emit-sbf` `.so` binary with **Anchor-idiomatic 0-byte `ix_data` record params**, **32-byte native `Pubkey` wire ABI**, **Anchor/Borsh `String`/`Bytes`** (length-prefixed 16-byte KV chunks + `u32 LE` wire format), `Map<_, String>`/`Map<_, Bytes>` inference, typed `seed [...]` PDA support (including 32-byte LE `u256`/`i256`), `Emit` logs via `sol_log` (incl. UTF-8), structured custom error codes (`100 + idx`), `MAX_ACCOUNTS = 16`, and `sol_invoke_signed_c` CPI helpers with pre-CPI owner/writable guards.

> Quick syntax lookup: see [`CHEATSHEET.md`](../../CHEATSHEET.md).

## Compiler Pipeline Architecture

```text
.zork source
  -> zork-diagnostics    (Span, Severity, Diagnostic shared types)
  -> zork-syntax         (indentation-aware lexer, AST, bitwise ops, match, array literals, clause parser)
  -> zork-checker        (safety rules E0201-E0226, W0201-W0203, E0309, opt-in E0210 + AST -> MirModule)
  -> zork-ir             (Control-Flow MirModule + typed MirExpr MirMetadata; ZirModule retired in v0.4.9)
  -> zork-verify         (QF_LIA SMT-LIB2 encoder + Z3 solver directly from MirModule)
  -> zork-backend-evm    (MIR -> strict Yul, pure-Rust Keccak-256 ABI, native .bin asm)
  -> zork-backend-solana (modular lib/idl/type_info/ir_ll/rust_sbf -> .ll + .idl.json + .rs / .so SBPF v3)
  -> zork-fmt            (AST round-trip validated formatter & whitespace/CRLF normalizer)
  -> zork-lsp            (stdio JSON-RPC 2.0 diagnostics incl. W0201-W0203/W0301/W0302/E0210, completions, hover)
  -> zorkc               (CLI: init, check, verify, build, fmt)
```

---

## 1. Non-Negotiable Lexical Rules (`E0001`–`E0005`)

1. **2-space indentation convention** — NO tabs (`E0001`), NO curly braces `{}`. The lexer tracks an indentation stack and raises `E0002` when a dedent does not match any enclosing indent level.
2. **Boolean negation is `not`**, never `!` (`E0003`). `!=` is valid for inequality.
3. **Boolean combinators are `and` / `or`**, never `&&` / `||` (unexpected chars raise `E0005`).
4. **Strings** use double quotes `"` with escapes `\n`, `\"`, `\\`. Unterminated strings raise `E0004`.
5. **Comments** start with `#` and run to end of line (full-line or inline).
6. **Numeric literals**:
   - Decimal integers with optional `_` separators and optional typed suffixes (`u8`/`u16`/`u32`/`u64`/`u128`/`u256`, `i8`/`i16`/`i32`/`i64`/`i128`/`i256`): `1_000_000`, `1u8`, `42u64`, `0xffu8`, `-5i32`, `0`
   - Fixed-point decimals: `1.5`, `0.001`
   - Hex literals: `0x...` / `0X...` (empty hex before suffix like `0xu8` raises `E0006`)
   - Out-of-range or negative-unsigned typed literals raise `E0221`.
7. **Keywords**: `contract`, `version`, `upgradeable`, `import`, `interface`, `implements`, `const`, `role`, `struct`, `enum`, `singleton`, `entity`, `resource`, `seed`, `event`, `indexed`, `error`, `invariant`, `init`, `action`, `view`, `helper`, `by`, `anyone`, `caller`, `owner`, `requires`, `automated`, `every`, `when`, `ensures`, `does`, `emits`, `else`, `fail`, `let`, `mut`, `if`, `match`, `for`, `in`, `return`, `transfer`, `mint`, `burn`, `create`, `destroy`, `from`, `to`, `call`, `and`, `or`, `not`, `true`, `false`, `old`.
8. **Contextual identifiers**: `caller`, `owner`, `from`, `to`, `mint`, `transfer`, `burn`, and `by` may also be used as field/parameter/variable/event-param names (`expect_ident`).

---

## 2. Full Grammar & Declaration Reference

### Program Top Level
```zork
import std::token            # resolved as std/token.zork (relative to CWD or source dir)
import std::access           # supports ::, ., / in import paths

interface Fungible           # indented block; parsed and skipped into AST
  view total_supply() -> u128

contract MyContract implements Fungible
  version 2
  upgradeable by governance  # optional upgradeability auth expr
  @evm(slot: 0)              # @attr(...) lines accepted at contract/init/action scope (currently skipped)
```

### Contract Items

| Construct | Exact Syntax | Purpose |
|---|---|---|
| `version` | `version 2` | Contract version integer (`u64`, defaults to `1` in IR). |
| `upgradeable` | `upgradeable by <expr>` | Declares upgrade authorization expression (parsed, skipped into IR). |
| `const` | `const FEE_BPS: u128 = 50` | Typed constant declaration. |
| `role` | `role Guardian = config.guardian` | Named authority alias expression. |
| `enum` | `enum Status`<br>`  Open`<br>`  Closed(u64)` | Variant enum (optional parenthesized payload tokens). |
| `struct` | `struct Pair`<br>`  a: u128 = 0` | Plain composite data record. |
| `entity` | `entity Pool`<br>`  seed ["pool", authority]`<br>`  authority: Address`<br>`  paused: Bool = false` | Shared on-chain state record with optional Solana-style PDA `seed [...]` and default field values. |
| `singleton entity` | `singleton entity TokenLedger`<br>`  balances: Dict<Address, u256>` | Single-instance contract-wide state record (Solidity-style global storage; duplicate params rejected by `E0220`). |
| `resource` | `resource TokenBalance`<br>`  owner: Address`<br>`  amount: Amount<u128, decimals: 6>` | Linear Move-style value holding tokens/assets. Cannot be double-destroyed (`E0203`) or self-transferred (`E0208`). |
| `event` | `event Transfer(from: indexed Address, to: indexed Address, value: u256)` | On-chain event declaration (up to 3 `indexed` topic parameters, `E0309`). |
| `error` | `error InsufficientFunds("not enough")`<br>`error BadAmount(amt: u128)` | Custom error with either a string message or typed parameters. |
| `invariant` | `invariant supply_non_negative`<br>`  pool.total >= 0` | Contract property indented under `invariant <name>`. |
| `init` | `init(config: mut Config, admin: Address)`<br>`  requires quorum > 0`<br>`  does`<br>`    config.admin = admin` | Deploy-time constructor. No `by` clause required. On EVM, `Address` params automatically revert if `0x0`. |
| `action` | `action foo(a: mut Pool, x: u128) -> u128`<br>`  by a.authority`<br>`  automated every a.interval when a.active`<br>`  requires x > 0 else "zero"`<br>`  does`<br>`    ...`<br>`  ensures a.total >= old(a.total)`<br>`  emits Foo(caller, x)` | State-changing entrypoint. `by` is **mandatory** (`E0201`). Clauses inside `action` may appear in any order, though canonical order is `by` -> `automated` -> `requires` -> `does` -> `ensures` -> `emits`. |
| `view` | `view balance_of(v: TokenBalance) -> u128`<br>`  return v.amount` | Read-only pure query function. Return type `-> Type` is **mandatory**. State mutation, transfer, mint, burn, create, destroy, and call are rejected (`E0206`). |
| `helper` | `helper apply_bps(amount: u128, bps: u128) -> u128`<br>`  return (amount * bps) / 10000` | Internal helper function (`-> Type` optional). |

### Authorization Clause (`by`)
- `by caller` — any transaction signer (`msg.sender` / Solana signer).
- `by anyone` — permissionless (cannot contain `mint`, `burn`, or `destroy`, `E0209`).
- `by owner` — special keyword expression (`MirValue::Owner`).
- `by <expr>` — e.g. `by vault.owner`, `by config.governance`, `by config.admin`. On EVM, non-`anyone`/non-`caller` auth automatically checks `caller() != 0` and `caller() == <expr>`.

### Automation Clause (`automated`)
```zork
automated every sub.interval when sub.active
```
- `when <cond>` is optional.
- On EVM, emits a timestamp guard and auto-generates Chainlink-compatible `checkUpkeep(bytes)` (Yul + native asm) and `performUpkeep(bytes)` (Yul).
- On Solana, sets `"automated": true` in `.idl.json` (and sets `isSigner: false` for accounts on that instruction) and emits a `Clock::unix_timestamp` guard comment in LLVM IR.

---

## 3. Type System & EVM ABI Mapping

| Zork Type | EVM ABI Type (`abi.rs`) | Notes |
|---|---|---|
| `Bool` | `bool` | Literals: `true`, `false` |
| `Address` | `address` | In `init`, EVM rejects `address(0)` automatically |
| `String` | `string` | Double-quoted string literal (supports dynamic ABI-encoded `String` returns on EVM) |
| `Bytes` | `bytes` | Raw byte slice (supports dynamic ABI-encoded `Bytes` returns on EVM) |
| `u8`, `u16`, `u32`, `u64`, `u128`, `u256` | `uint8`..`uint256` | Checked unsigned ints; `>= 0` assumed in Z3 |
| `i8`, `i16`, `i32`, `i64`, `i128`, `i256` | `int8`..`int256` | Signed ints |
| `Amount<T, decimals: N>` | `uint128` | Domain-unit-safe decimal amount (`E0204`). `lower_mir.rs` hardcodes `bits: 128` regardless of `T` (e.g., `Amount<u256, decimals: 18>` also becomes `uint128`). |
| `List<T>` | `<abi(T)>[]` | Dynamic list |
| `Array<T, N>` | `<abi(T)>[N]` | Fixed-length array (indexed with `arr[idx]`) |
| `Dict<K, V>` | mapping | Key-value mapping type; exact alias of `Map<K, V>` (supports nested `Dict<Address, Dict<Address, u256>>` and `Map<_, String/Bytes>`) |
| `Bps` | `bytes32` (fallback) | Recognized as non-negative `Int` in `zork-verify` |
| Any `entity`/`resource`/`struct`/`enum` | `bytes32` | Treated as `MirType::Record(name)` |

**Parameter mutability**:
- Immutable: `config: Config`
- Mutable: `config: mut Config` (required to assign `config.field = ...`, else `E0205`)

---

## 4. Statements, Expressions & Operator Precedence

### Statements
```zork
let x = a + b                 # immutable local; binary RHS lowers to CheckedBinOp!
let mut y = 0                 # mutable local
target.field = value          # state mutation (requires `mut` param)
arr.scores[idx] = value       # array/index write (slot-0 wrap-around guard in EVM asm)
transfer amount from src to dst
mint amount to dst            # forbidden under `by anyone` (E0209)
burn amount from src          # forbidden under `by anyone` (E0209)
create Deposit(owner: caller, amount: amt)
destroy ticket                # forbidden twice (E0203) or under `by anyone` (E0209)
call target_fn(a, b)          # external interaction (sets CEI barrier)
call mod::target_fn(a, b)     # module-qualified external call
if cond
  ...
else
  ...
for item in items
  ...
fail "reason"
return                        # or `return expr`
```

> **Note**: `match` is implemented as a statement (`Stmt::Match`, with `E0215` unknown-variant checks). Expression-position `match` is not yet supported.

### Operator Precedence (Lowest -> Highest)
1. `or`
2. `and`
3. `==`, `!=`, `<`, `<=`, `>`, `>=`
4. `|` (bitwise OR)
5. `^` (bitwise XOR)
6. `&` (bitwise AND)
7. `<<`, `>>` (bit shifts)
8. `+`, `-` (`safeAdd` / `safeSub`)
9. `*`, `/`, `%` (`safeMul` / `safeDiv` / `safeMod`)
10. `not`, `~`, unary `-` (prefix unary)
11. `.field`, `[index]` (postfix), `fn(args)`, `old(expr)`, `Enum::Variant`, `[...]`, `(expr)`

---

## 5. Compile-Time Safety & Error Codes (`E0001`–`E0309`)

| Code | Stage | Meaning | How to Fix |
|---|---|---|---|
| `E0001` | Lexer | Tab character used for indentation | Replace tabs with 2 spaces |
| `E0002` | Lexer | Inconsistent indentation level on dedent | Align strictly to enclosing 2-space blocks |
| `E0003` | Lexer | Unexpected `!` operator | Replace `!cond` with `not cond` |
| `E0004` | Lexer | Unterminated string literal | Close the `"` string |
| `E0005` | Lexer | Unexpected character (e.g. `{`, `}`, `&&`, `||`) | Remove braces; use `and`/`or` |
| `E0100` | Parser | Syntax / unexpected token error | Check clause keywords and newlines |
| `E0201` | Checker | `action` missing mandatory `by` clause | Add `by caller`, `by anyone`, `by owner`, or `by <expr>` |
| `E0202` | Checker | CEI / reentrancy violation: assignment, `mint`, or `burn` after `transfer` or `call` | Move all state writes, `mint`, and `burn` **before** `transfer`/`call` |
| `E0203` | Checker | Linear resource destroyed more than once (`destroy x` twice) | Destroy each resource at most once per action |
| `E0204` | Checker | `Amount<T, decimals: N>` unit mismatch on assignment | Use matching `decimals:` values |
| `E0205` | Checker | Invalid assignment target, reassigning immutable `let`/`for` var, or mutating a non-`mut` parameter | Mark parameter/local as `mut` and assign to a valid l-value |
| `E0206` | Checker | Impure `view` (mutation, transfer, mint, burn, create, destroy, external or impure helper call) | Keep `view` read-only (`let` / `return` only) |
| `E0207` | Checker | Division or modulo by literal `0` | Guard denominator with `requires b > 0` and never divide/mod by `0` |
| `E0208` | Checker | Self-transfer double-spend hazard (`transfer amt from x to x`) | Ensure `from` and `to` are distinct |
| `E0209` | Checker | Privilege escalation: `mint`, `burn`, or `destroy` on a `by anyone` action (including via helper calls) | Restrict `by` to an authority (e.g. `by supply.authority`, `by owner`, `by caller`) |
| `E0210` | Checker (warning, opt-in) | Unguarded zero-amount `transfer` (silent by default; `--warn-zero-transfer`, LSP severity `2`) | Add `requires amount > 0` (or keep silent for EIP-20 zero-value transfers) |
| `E0215` | Checker | Dictionary value type mismatch or unknown `enum` variant in `match` | Match value type / declared enum variant |
| `E0220` | Checker | Duplicate parameters of the same `singleton entity` in one function | Pass each `singleton entity` at most once per function |
| `E0221` | Checker | Out-of-range or negative-unsigned typed integer literal (`300u8`, `-1u8`, `128i8`) | Use a literal within the suffix's bit-width bounds |
| `E0222` | Checker | Bare decimal literal is not supported | Use scaled integer units with `Amount<T, decimals: N>` |
| `E0223` | Checker | `old(...)` used outside an `ensures` clause | Move `old(...)` into `ensures` |
| `E0224` | Checker | Unsupported expression in declaration clause or lowering | Simplify expression (no silent fallback) |
| `E0225` | Checker | `value` attached to a local helper call | Only attach `value` to external calls |
| `E0226` | Checker | Recursive helper cycle or helper inline depth limit (`8`) exceeded | Remove recursion / flatten helper chain |
| `E0309` | Checker | Event declares more than 3 `indexed` parameters | Keep at most 3 `indexed` parameters per event |
| `W0201` | Checker (warning) | `upgradeable by` is recorded as metadata only | Proxy upgrade codegen is not yet emitted |
| `W0202` | Checker (warning) | `@attr(...)` decorator is recorded as metadata only | Recorded in AST, not applied by backends |
| `W0203` | Checker (warning) | `automated` `when` references a non-singleton record | Mark entity `singleton` to evaluate in EVM `checkUpkeep` |
| `W0301` | LSP (warning) | `validate_evm_mir` backend warning | Fix EVM incompatibility |
| `W0302` | LSP (warning) | `validate_solana_mir` backend warning | Fix Solana incompatibility (e.g. `payable` action) |

---

## 6. Compiler Semantics & Architecture Notes (`v0.4.10`)

What the `v0.4.10` compiler actually lowers, checks, and proves:

1. **Single-IR pipeline & full expression/control-flow lowering**:
   - `ZirModule` and `mir_bridge.rs` are retired; `lower_contract_to_mir` produces a single typed `MirModule` with typed `MirExpr` `MirMetadata` (`invariants`, `action_ensures`, `consts`, `roles`, `field.default`).
   - Lowers `init`, `action`, `view`, `helper` (inlined with depth limit `8` and cycle check `E0226`), `const`, `role`, `enum` (`Enum::Variant`), `struct`, `event`, `error`, and `ensures`.
   - `if` / `else if` / `else`, `match` statements, bitwise ops (`&`, `|`, `^`, `~`, `<<`, `>>`), array literals (`[...]`), bounded `for` (`Array<T, N>` or const `<= 64`, `E0216`), `fail`, immutable `let` / mutable `let mut`, nested `Dict`/`Map` reads/writes, comparisons (`==`, `!=`, `<`, `<=`, `>`, `>=`), `and`/`or`/`not`, and checked arithmetic (`safeAdd`/`safeSub`/`safeMul`/`safeDiv`/`safeMod`, signed & unsigned) are lowered end-to-end across both EVM and Solana.
2. **EVM backend specifics (`zork-backend-evm`)**:
   - Pure-Rust native bytecode assembler (`.bin`, zero `solc` required) supporting **Shanghai** (`PUSH0`, default), **Cancun** (EIP-1153 `TLOAD`/`TSTORE`/`MCOPY`), and **Osaka** (`CLZ`), plus strict auditable `.yul` and Keccak-256 `.abi.json`.
   - Pre-emit `validate_evm_mir` rejects invalid MIR (missing callees, unsupported dynamic external call args) without panicking.
   - `singleton entity` omits `bytes32` record IDs from EVM ABIs, selectors, and calldata (`std/token.zork`, `std/erc20.zork`, `examples/token.zork`, `examples/production/prod_token.zork`, `examples/token_suite/token.zork`, `examples/token_suite/modules/erc20_standard.zork`).
   - Actions are non-payable by default; opt in with `payable action` + `msg_value` (rejected atomically on Solana under `--target all`).
   - Real `CALL`/`STATICCALL` `ExternalCall` with return binding (`ret_dst`), ETH forwarding (`eth_value`), and revert bubbling; structured custom `error` ABI encoding (`keccak256` 4-byte selector + ABI args, lazy `else_bb` evaluation on `requires ... else Err(expr)`); `LOG1`–`LOG4` events with canonical 32-byte `keccak256("Event(types...)")` topic0 + up to 3 `indexed` topics; dynamic `String`/`Bytes` ABI encoding; overflow-safe `codesize()` guards on `init` dynamic string decoding; and Chainlink `checkUpkeep(bytes checkData)` / `performUpkeep(bytes)` with `checkData` forwarding.
3. **Solana backend specifics (`zork-backend-solana`)**:
   - Modularized into `lib.rs`, `idl.rs`, `type_info.rs`, `ir_ll.rs`, and `rust_sbf.rs`.
   - Dual SBPF v3 backends: standalone `sbf-solana-solana` LLVM IR (`.ll` → `.so` via `--emit-sbf`, **0 undefined symbols**) and zero-dependency `no_std` Rust SBF crate (`.rs` → `.so` via `cargo-build-sbf`).
   - Anchor-idiomatic 0-byte `ix_data` for entity/singleton record params (matching IDL `"args": []`), lossless 32-byte `Pubkey` wire ABI & paired `(lo, hi)` KV storage, Anchor/Borsh `String`/`Bytes` (length-prefixed 16-byte KV chunks + `u32 LE` wire encoding), `Map<_, String>` / `Map<_, Bytes>`, typed `seed [...]` PDA validation (including 32-byte LE `u256`/`i256`), `Emit` logs via `sol_log` (incl. UTF-8), structured custom error codes (`100 + idx`), `MAX_ACCOUNTS = 16`, `sol_get_clock_sysvar` for `automated`, and `sol_invoke_signed_c` CPI helpers (`std/solana.zork`).
   - Anchor-compatible `.idl.json` includes `accounts` (`isSigner`, `seeds`), `args`, `events`, `errors`, and `automated`.
4. **Formal Verification (`zork-verify` + Z3)**:
   - Encodes real SMT-LIB2 assertions directly from typed `MirModule`/`MirMetadata` with inductive action-step proofs, SSA `init` modeling, entity defaults, sound pre-state nested `Dict`/`Array` domain bounds, and `INIT_CHECK` satisfiability guards.
   - Reports counterexamples (`FAILED`) when violated, `VERIFIED` only on real Z3 proofs, and `SolverUnavailable` if `z3` is absent.
5. **Imports & Aliases**:
   - `zorkc` recursively resolves, parses, checks, and merges imported `.zork` files (`::` maps to `/`), exiting non-zero on missing or invalid imports.
   - `Dict<K, V>` and `Map<K, V>` are exact aliases.
6. **Current Known Scope Limits**:
   - `match` is statement-only (not yet expression-position).
   - Non-literal dynamic `string`/`bytes` custom error args in `asm.rs` still emit a `(32, word)` placeholder.
   - `upgradeable by` (`W0201`), `@attr(...)` (`W0202`), and non-singleton `checkUpkeep` `when` (`W0203`) emit warnings / metadata only.
   - Native `ecrecover` / Ed25519 signature recovery is not yet built in.

---

## 7. Standard Library (`std/`, 15 Embedded Modules — see `std/README.md`)

| Import | Contract | Key Types | Actions / Helpers |
|---|---|---|---|
| `std::token` | `StdToken` | `resource TokenBalance { owner, amount: Amount<u128, decimals: 6> }`<br>`entity Supply { authority, total: Amount<u128, decimals: 6> = 0 }` | `mint(supply: mut Supply, recipient: mut TokenBalance, amount)` (`by supply.authority`)<br>`transfer(sender: mut TokenBalance, recipient: mut TokenBalance, amount)` (`by sender.owner`) |
| `std::access` | `StdAccess` | `entity AccessControl { owner, pending_owner, guardian, paused: Bool = false }`<br>Events: `OwnershipProposed`, `OwnershipAccepted`, `Paused` | `propose_owner(ac: mut AccessControl, next_owner: Address)` (`by ac.owner`)<br>`accept_owner(ac: mut AccessControl)` (`by ac.pending_owner`)<br>`pause(ac: mut AccessControl)` (`by ac.guardian`) |
| `std::dao` | `StdDao` | Roles: `Guardian`, `Governance`<br>`resource TokenBalance`, `entity Config`, `entity Proposal` | `vote(config: Config, proposal: mut Proposal, weight: u128)` (`by caller`)<br>`execute_proposal(config: Config, proposal: mut Proposal, treasury: mut TokenBalance, dest: mut TokenBalance)` (`by config.governance`) |
| `std::autopay` | `StdAutoPay` | `resource TokenBalance`, `entity Subscription { payer, payee, amount, interval = 2592000, last_paid = 0, active = true }` | `charge(sub: mut Subscription, from_vault: mut TokenBalance, to_vault: mut TokenBalance)` (`by anyone`, `automated every sub.interval when sub.active`) |
| `std::math` | `StdMath` | `entity MathState { result: u128 = 0 }`<br>Event: `MathComputed(op: String, result: u128)` | `helper apply_bps(amount: u128, bps: u128) -> u128`<br>`checked_add`, `checked_sub`, `checked_mul`, `checked_div` (`(state: mut MathState, a: u128, b: u128) -> u128`, `by anyone`, use `let r = a <op> b`) |
| `std::erc20` | `StdErc20` | `singleton entity TokenConfig`, `singleton entity TokenLedger` | MetaMask-ready EIP-20: `name`, `symbol`, `decimals`, `totalSupply`, `balanceOf`, `allowance`, `transfer`, `approve`, `transferFrom`, `mint`, `burn` (`by caller`) |
| `std::solana` | `StdSolana` | Typed CPI wrappers (`by owner`) | `system_create_account`, `spl_initialize_mint`, `spl_mint_to`, `spl_transfer`, `spl_burn`, `require_owner` |
| `std::escrow` | `StdEscrow` | `resource Deposit { owner, amount: Amount<u128, decimals: 6> }`<br>`entity Deal { buyer, seller, amount, released: Bool = false }` | `release(deal: mut Deal, escrow_vault: mut Deposit, seller_vault: mut Deposit)` (`by deal.buyer`) |
| `std::vesting` | `StdVesting` | `resource TokenBalance`, `entity VestingSchedule { beneficiary, total_amount, released = 0, cliff_ts, interval = 2592000, last_claimed = 0 }` | `release(schedule: mut VestingSchedule, source: mut TokenBalance, dest: mut TokenBalance, amount)` (`by anyone`, `automated every schedule.interval when schedule.total_amount > schedule.released`) |
| `std::multisig` | `StdMultisig` | `resource TokenBalance`, `entity MultisigConfig { threshold: u64, owner_count: u64 }`, `entity TxProposal { id: u64, amount, approvals: u64 = 0, executed: Bool = false }` | `approve(proposal: mut TxProposal)` (`by caller`)<br>`execute(config: MultisigConfig, proposal: mut TxProposal, vault: mut TokenBalance, dest: mut TokenBalance)` (`by caller`) |

---

## 8. Reference Examples (`examples/`)

| File | Demonstrates |
|---|---|
| `examples/lending_suite/` | Cross-chain lending (`CrossChainLending` + live ZorkLend `dapp/`), `checkUpkeep`, liquidation branches |
| `examples/insurance_suite/` | Parametric insurance pool (`ParametricInsurance`), `risk_balance` resource, `String`/`Bytes` metadata |
| `examples/supply_chain_suite/` | Supply chain ledger (`SupplyChainLedger`), `seal` resource, disputes, `String`/`Bytes` labels |
| `examples/token_suite/modules/erc20_standard.zork` | MetaMask-ready EIP-20 using `singleton entity`, `indexed` events, `Dict`/`Map`, and dynamic `String` returns |
| `examples/production/prod_vault.zork` | Production vault with `helper`, `Dict` shares, `indexed` events, and guarded transfers |
| `examples/solana_cpi/` | Native Solana `sol_invoke_signed_c` CPI helpers (`system_create_account`, `spl_initialize_mint`, `spl_mint_to`, `spl_transfer`, `spl_burn`, `require_owner`) and `seed [...]` PDAs |
| `examples/token.zork` | Minimal token `mint` and `transfer` |
| `examples/vault.zork` | Deposit/withdraw vault with CEI ordering |
| `examples/escrow.zork` | Two-party escrow release |
| `examples/dao.zork` | Governance proposal voting and execution |
| `examples/autopay.zork` | Recurring `automated` subscription payments |
| `examples/production_dao.zork` | Multi-import DAO with `upgradeable`, `role`, pause/unpause, timelock, and `automated` payroll |
| `examples/voting.zork` | Election/candidate vote tallying and closing |
| `examples/named_token.zork` | Token metadata (`String`), `mint`, `transfer`, and `burn` |
| `examples/init_vault.zork` | Deploy-time `init(...)` constructor with `requires` |
| `examples/registry.zork` | `Array<u128, 4>`, `List<Address>`, and `board.scores[idx]` read/write |
| `examples/staking.zork` | Staking pool with `init`, `stake`, `unstake`, `pause` |
| `examples/marketplace.zork` | Listing, atomic `buy_item`, and `cancel_listing` |
| `examples/crowdfund.zork` | Campaign `init`, `contribute`, `finalize`, `cancel` |

---

## 9. CLI Workflow (Always Run After Writing a Contract)

```bash
# 0. Scaffold a new project with std/{math,token,erc20,solana}.zork + CI
cargo run -q -p zorkc -- init my-project

# 1. Static type & Web3 safety checks (E0001-E0209, E0220, E0221, E0309) + imported std modules
cargo run -q -p zorkc -- check path/to/contract.zork

# 1b. Optional: enable opt-in E0210 warning for unguarded zero-amount transfers
cargo run -q -p zorkc -- check --warn-zero-transfer path/to/contract.zork

# 2. Formal SMT check with Z3 (requires `z3` in PATH)
cargo run -q -p zorkc -- verify path/to/contract.zork

# 3. Build for EVM (.bin via native asm, .yul, .abi.json) and/or Solana (.ll, .idl.json, .rs)
cargo run -q -p zorkc -- build path/to/contract.zork --target all -o out

# 3b. Optional: EVM build with Cancun/Osaka EIP-1153 transient-storage reentrancy guard
cargo run -q -p zorkc -- build path/to/contract.zork --target evm --evm-version cancun -o out

# 3c. Optional: Solana SBPF v3 ELF build (.so)
cargo run -q -p zorkc -- build path/to/contract.zork --target solana --emit-sbf -o out

# 4. Format (prints to stdout; trims trailing whitespace, normalizes newlines)
cargo run -q -p zorkc -- fmt path/to/contract.zork

# 5. Run full workspace tests
cargo test --workspace
```

---

## 10. Idiomatic Contract Template

```zork
import std::token
import std::math

contract SafeVault
  version 2

  entity Config
    admin: Address
    total_deposited: Amount<u128, decimals: 6> = 0
    interval: u64 = 86400
    paused: Bool = false

  resource TokenBalance
    owner: Address
    amount: Amount<u128, decimals: 6>

  event Deposited(user: Address, amount: Amount<u128, decimals: 6>)
  event Withdrawn(user: Address, amount: Amount<u128, decimals: 6>)
  event Paused(by: Address)

  invariant total_non_negative
    config.total_deposited >= 0

  init(config: mut Config, admin: Address)
    does
      config.admin = admin
      config.paused = false

  action deposit(config: mut Config, user_vault: mut TokenBalance, pool_vault: mut TokenBalance, amount: Amount<u128, decimals: 6>)
    by caller
    requires not config.paused
    requires amount > 0
    requires user_vault.amount >= amount
    does
      let next_total = config.total_deposited + amount
      config.total_deposited = next_total
      transfer amount from user_vault to pool_vault
    emits Deposited(caller, amount)

  action withdraw(config: mut Config, user_vault: mut TokenBalance, pool_vault: mut TokenBalance, amount: Amount<u128, decimals: 6>)
    by user_vault.owner
    requires not config.paused
    requires amount > 0
    requires pool_vault.amount >= amount
    does
      let next_total = config.total_deposited - amount
      config.total_deposited = next_total
      transfer amount from pool_vault to user_vault
    emits Withdrawn(caller, amount)

  action pause(config: mut Config)
    by config.admin
    requires not config.paused
    does
      config.paused = true
    emits Paused(caller)
```

---

## 11. Agent Audit & Review Checklist

When reviewing or writing any `.zork` contract, verify:
- [ ] Pure 2-space indentation, zero tabs, zero braces, `not`/`and`/`or` (no `!`/`&&`/`||`).
- [ ] Every `action` declares an explicit `by` clause (`E0201`).
- [ ] Every mutated parameter is marked `mut` (`E0205`).
- [ ] All state assignments, `mint`, and `burn` happen **before** any `transfer` or `call` (`E0202`).
- [ ] No resource is destroyed twice (`E0203`) or self-transferred (`E0208`).
- [ ] No `mint`, `burn`, or `destroy` appears on a `by anyone` action (`E0209`).
- [ ] No mixing of `Amount<u128, decimals: 6>` and `Amount<u128, decimals: 18>` (`E0204`).
- [ ] No division or modulo by `0` (`E0207`); guard divisors with `requires b > 0`.
- [ ] Every `view` is completely pure (`E0206`).
- [ ] Checked arithmetic in actions uses `let r = a <op> b` so `CheckedBinOp` lowers to `safeAdd`/`safeSub`/`safeMul`/`safeDiv`/`safeMod`.
- [ ] `zorkc check`, `zorkc verify` (if `z3` installed), and `zorkc build --target all -o out` all succeed cleanly.
