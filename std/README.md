# Zork Standard Library (`std/`)

Zork ships **15 audited, formally verified standard library modules** for EVM and Solana smart contracts.

All modules are **embedded directly inside `zorkc` and `zork-lsp`** (via `crates/zork-syntax/src/stdlib.rs`), so `import std::<module>` works anywhere after `cargo install zorkc` — even with no local `std/` directory present.

---

## How Imports Resolve

For every `import` statement (e.g. `import std::math` or `import modules::erc20_core`), `zorkc` checks in order:

1. **Relative to the importing file**: `<file_dir>/<path>.zork`
2. **Relative to current working directory**: `./<path>.zork`
3. **Walking parent directories**: `<ancestor>/<path>.zork` (workspace-root `std/`)
4. **Embedded stdlib fallback**: `zork_syntax::stdlib::get(import_path)` (for `std::*` only)

This means:
- **Local `.zork` imports** (e.g. `import helpers`, `import modules::erc20_core`) always resolve from disk and work recursively.
- **Zero-config `std::*` imports** work anywhere out of the box.
- **Local overrides** work automatically: placing a custom `std/math.zork` next to your contract overrides the embedded copy.

---

## Quick Usage

```zork
import std::math
import std::ownable
import std::pausable

contract MyVault
  version 1

  singleton entity VaultState
    owner: Address
    balance: u128 = 0

  init(v: mut VaultState, owner_addr: Address)
    requires owner_addr != 0
    does
      v.owner = owner_addr

  action deposit(v: mut VaultState, amount: u128) -> u128
    by caller
    requires amount > 0
    does
      let capped = clamp(amount, 1, 1_000_000)
      v.balance = v.balance + capped
      return v.balance
```

To scaffold a new project with all 15 modules copied locally into `std/`:

```bash
zorkc init my-project
```

---

## Module Reference (15 Modules)

| Import | Contract | Purpose | Key Types / Entrypoints | Targets |
|---|---|---|---|---|
| `std::access` | `StdAccess` | Two-step ownership, guardian & pause | `AccessControl`, `init`, `propose_owner`, `accept_owner`, `set_guardian`, `pause`, `unpause` | EVM + Solana |
| `std::autopay` | `StdAutoPay` | Recurring automated subscriptions | `Subscription`, `TokenBalance`, `charge` (`automated`), `cancel` | EVM + Solana |
| `std::dao` | `StdDao` | Governance proposals & CEI execution | `Config`, `Proposal`, `TokenBalance`, `vote`, `execute_proposal` | EVM + Solana |
| `std::erc20` | `StdErc20` | MetaMask-ready EIP-20 (`singleton entity`) | `TokenConfig`, `TokenLedger`, `name`, `symbol`, `decimals`, `totalSupply`, `balanceOf`, `allowance`, `transfer`, `approve`, `transferFrom`, `mint`, `burn` | EVM + Solana |
| `std::erc721` | `StdErc721` | Standard NFT (`singleton entity`) | `NftConfig`, `NftLedger`, `name`, `symbol`, `totalSupply`, `balanceOf`, `ownerOf`, `getApproved`, `mint`, `approve`, `transferFrom`, `burn` | EVM + Solana |
| `std::escrow` | `StdEscrow` | Two-party atomic escrow & refund | `Deal`, `Deposit`, `release`, `refund` | EVM + Solana |
| `std::math` | `StdMath` | Checked arithmetic & math helpers | `MathState`, helpers `apply_bps`, `min`, `max`, `clamp`, `percent_of`; actions `checked_add`, `checked_sub`, `checked_mul`, `checked_div`, `checked_mod` | EVM + Solana |
| `std::multisig` | `StdMultisig` | M-of-N approvals & execution | `MultisigConfig`, `TxProposal`, `TokenBalance`, `approve`, `execute` | EVM + Solana |
| `std::ownable` | `StdOwnable` | Minimal two-step ownership | `OwnableState`, `owner`, `pendingOwner`, `propose_owner`, `accept_owner`, `renounce_owner` | EVM + Solana |
| `std::pausable` | `StdPausable` | Emergency circuit breaker | `PauseState`, `isPaused`, `pauser`, `pause`, `unpause`, `set_pauser` | EVM + Solana |
| `std::reentrancy` | `StdReentrancy` | Explicit mutex guard | `GuardState`, `isLocked`, `lock`, `unlock` | EVM + Solana |
| `std::solana` | `StdSolana` | Native Solana CPI intrinsic wrappers | `system_create_account`, `spl_initialize_mint`, `spl_mint_to`, `spl_transfer`, `spl_burn`, `require_owner` | Solana only |
| `std::timelock` | `StdTimelock` | Delayed execution queue (`eta`) | `TimelockConfig`, `QueuedTx`, `queue`, `execute`, `cancel` | EVM + Solana |
| `std::token` | `StdToken` | Linear resource token primitives | `TokenBalance`, `singleton entity Supply`, `mint`, `transfer` | EVM + Solana |
| `std::vesting` | `StdVesting` | Cliff + periodic automated vesting | `VestingSchedule`, `TokenBalance`, `release` (`automated`, `released_within_total` invariant) | EVM + Solana |

> **Note:** `std::solana` contains Solana CPI intrinsics (`sol_invoke_signed_c`) and should be built with `--target solana`.

---

## Checking & Maintaining `std/`

Every module is verified by:

1. **Static safety check**: `zorkc check std/<name>.zork`
2. **Z3 formal verification**: `zorkc verify std/<name>.zork`
3. **Dual-chain build**: `zorkc build std/<name>.zork --target all -o out` (`--target solana` for `solana.zork`)
4. **Embedded sync test**: `cargo test -p zork-syntax embedded_stdlib_parses_and_matches_repo_root` guarantees `crates/zork-syntax/std/` matches `std/` byte-for-byte.

Run all checks at once:

```bash
for f in std/*.zork; do
  zorkc check "$f" || exit 1
  zorkc verify "$f" || exit 1
done
cargo test -p zork-syntax embedded_stdlib_parses_and_matches_repo_root
```

When editing or adding a module in `std/`:
1. Copy the updated file(s) into `crates/zork-syntax/std/`.
2. Register any new file in `crates/zork-syntax/src/stdlib.rs` (`FILES`).
3. Run `cargo test --workspace` and `zorkc check`/`verify`/`build` on the changed module(s).
