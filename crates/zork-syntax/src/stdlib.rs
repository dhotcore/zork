//! Embedded Zork standard library (`std/*.zork`).
//!
//! Bundled directly into `zork-syntax` so `cargo install zorkc` and
//! `cargo install zork-lsp` always ship the full standard library with zero
//! external filesystem dependency.

/// Pairs of `(filename, source)` for every module in `std/`.
pub const FILES: &[(&str, &str)] = &[
    ("access.zork", include_str!("../std/access.zork")),
    ("autopay.zork", include_str!("../std/autopay.zork")),
    ("dao.zork", include_str!("../std/dao.zork")),
    ("erc20.zork", include_str!("../std/erc20.zork")),
    ("erc721.zork", include_str!("../std/erc721.zork")),
    ("escrow.zork", include_str!("../std/escrow.zork")),
    ("math.zork", include_str!("../std/math.zork")),
    ("multisig.zork", include_str!("../std/multisig.zork")),
    ("ownable.zork", include_str!("../std/ownable.zork")),
    ("pausable.zork", include_str!("../std/pausable.zork")),
    ("reentrancy.zork", include_str!("../std/reentrancy.zork")),
    ("solana.zork", include_str!("../std/solana.zork")),
    ("timelock.zork", include_str!("../std/timelock.zork")),
    ("token.zork", include_str!("../std/token.zork")),
    ("vesting.zork", include_str!("../std/vesting.zork")),
];

/// Looks up an embedded standard library module by import path (e.g. `"std::math"`).
pub fn get(import_path: &str) -> Option<&'static str> {
    let normalized = import_path.replace(['.', '/'], "::");
    let name = normalized.strip_prefix("std::")?;
    let filename = format!("{name}.zork");
    FILES
        .iter()
        .find(|(f, _)| *f == filename)
        .map(|(_, src)| *src)
}
