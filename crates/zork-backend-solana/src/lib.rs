//! Direct Solana SBF LLVM IR, Rust SBF crate, and IDL JSON code generator (MIR -> SBF/LLVM IR/IDL).

mod idl;
mod ir_ll;
mod rust_sbf;
mod type_info;

use zork_ir::mir::MirModule;

pub use idl::{emit_idl_json_from_mir, try_emit_idl_json_from_mir};
pub use ir_ll::{emit_llvm_ir_from_mir, emit_llvm_ir_sbf_v3_from_mir, emit_llvm_ir_with_options};
pub use rust_sbf::emit_sbf_rust_crate;
pub use type_info::validate_solana_mir;

/// Fallible variant of [`emit_llvm_ir_with_options`] that rejects unsupported EVM-only features
/// (such as `payable` actions and unshadowed `msg_value` reads) instead of panicking.
pub fn try_emit_llvm_ir_with_options(mir: &MirModule, sbf_v3_syscalls: bool) -> Result<String, String> {
    validate_solana_mir(mir)?;
    Ok(emit_llvm_ir_with_options(mir, sbf_v3_syscalls))
}

/// Fallible variant of [`emit_sbf_rust_crate`] that rejects unsupported EVM-only features
/// (such as `payable` actions and unshadowed `msg_value` reads) instead of panicking.
pub fn try_emit_sbf_rust_crate(mir: &MirModule) -> Result<String, String> {
    validate_solana_mir(mir)?;
    Ok(emit_sbf_rust_crate(mir))
}
