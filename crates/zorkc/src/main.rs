use std::collections::HashSet;
use std::env;
use std::fs;
use std::path::{Path, PathBuf};
use std::process;

fn resolve_import_path(imp: &str, base_file: &Path) -> Option<PathBuf> {
    let rel = imp.replace("::", "/") + ".zork";
    let base_dir = base_file.parent().unwrap_or(Path::new("."));
    let local_candidate = base_dir.join(&rel);
    if local_candidate.exists() {
        return Some(local_candidate);
    }
    let cwd_candidate = PathBuf::from(&rel);
    if cwd_candidate.exists() {
        return Some(cwd_candidate);
    }
    // Walk up ancestors from the importing file to locate workspace-root std/*.zork
    if let Ok(canon) = base_dir.canonicalize() {
        for ancestor in canon.ancestors() {
            let candidate = ancestor.join(&rel);
            if candidate.exists() {
                return Some(candidate);
            }
        }
    }
    None
}

fn load_imports_recursive(
    imports: &[String],
    base_file: &Path,
    visited: &mut HashSet<PathBuf>,
    imported_contracts: &mut Vec<zork_syntax::ast::Contract>,
) {
    for imp in imports {
        let (candidate, imp_src) = if let Some(found) = resolve_import_path(imp, base_file) {
            let canonical = found.canonicalize().unwrap_or_else(|_| found.clone());
            if !visited.insert(canonical) {
                continue;
            }
            let src = match fs::read_to_string(&found) {
                Ok(s) => s,
                Err(e) => {
                    eprintln!("error: failed to read import '{}' ({}): {e}", imp, found.display());
                    process::exit(1);
                }
            };
            (found, src)
        } else if let Some(embedded) = zork_syntax::stdlib::get(imp) {
            let virtual_path = PathBuf::from(format!("<embedded>/{}.zork", imp.replace("::", "/")));
            if !visited.insert(virtual_path.clone()) {
                continue;
            }
            (virtual_path, embedded.to_string())
        } else {
            eprintln!("error: import '{}' not found (referenced from {})", imp, base_file.display());
            process::exit(1);
        };
        let mut imp_prog = match zork_syntax::parse_source(&imp_src) {
            Ok(p) => p,
            Err(d) => {
                eprintln!(
                    "error parsing import '{}' [{}]: {} (bytes {}..{})",
                    imp, d.code, d.message, d.span.start, d.span.end
                );
                process::exit(1);
            }
        };
        load_imports_recursive(&imp_prog.imports, &candidate, visited, imported_contracts);
        if !imported_contracts.is_empty() {
            for c in &mut imp_prog.contracts {
                zork_checker::merge_imported_contracts(c, imported_contracts);
            }
        }
        if let Err(diags) = zork_checker::check_program(&imp_prog) {
            for d in diags {
                eprintln!("error in import '{}' [{}]: {}", imp, d.code, d.message);
            }
            process::exit(1);
        }
        for c in imp_prog.contracts {
            imported_contracts.push(c);
        }
    }
}

fn print_usage() {
    eprintln!("Usage:");
    eprintln!("  zorkc init   <name>");
    eprintln!("  zorkc check  <file.zork> [--warn-zero-transfer]");
    eprintln!("  zorkc verify <file.zork>");
    eprintln!(
        "  zorkc build  <file.zork> [--target evm|solana|all] [--evm-version shanghai|cancun|osaka] [--emit-sbf] [--warn-zero-transfer] [-o <dir>]"
    );
    eprintln!("  zorkc fmt    <file.zork>");
}

fn project_contract_name(raw: &str) -> String {
    let base = Path::new(raw)
        .file_name()
        .and_then(|s| s.to_str())
        .unwrap_or(raw);
    let mut out = String::new();
    for part in base.split(|c: char| !c.is_ascii_alphanumeric()) {
        if part.is_empty() {
            continue;
        }
        let mut chars = part.chars();
        if let Some(first) = chars.next() {
            if out.is_empty() && first.is_ascii_digit() {
                out.push('C');
            }
            out.push(first.to_ascii_uppercase());
            for c in chars {
                out.push(c);
            }
        }
    }
    if out.is_empty() {
        "Starter".to_string()
    } else {
        out
    }
}

fn init_project(target_dir: &Path, name: &str) -> Result<(), String> {
    if name.trim().is_empty() {
        return Err("project name cannot be empty".to_string());
    }
    if target_dir.exists() {
        let mut entries = fs::read_dir(target_dir)
            .map_err(|e| format!("failed to inspect {}: {e}", target_dir.display()))?;
        if entries.next().is_some() {
            return Err(format!(
                "directory '{}' already exists and is not empty",
                target_dir.display()
            ));
        }
    }

    let std_dir = target_dir.join("std");
    let wf_dir = target_dir.join(".github").join("workflows");
    fs::create_dir_all(&std_dir)
        .map_err(|e| format!("failed to create {}: {e}", std_dir.display()))?;
    fs::create_dir_all(&wf_dir)
        .map_err(|e| format!("failed to create {}: {e}", wf_dir.display()))?;

    let contract_name = project_contract_name(name);
    let contract_src = format!(
        r#"import std::math

contract {contract_name}
  version 1

  singleton entity CounterState
    owner: Address
    count: u128 = 0

  event Incremented(by: indexed Address, new_count: u128)

  invariant count_non_negative
    state.count >= 0

  init(state: mut CounterState, owner_addr: Address)
    requires owner_addr != 0
    does
      state.owner = owner_addr
      state.count = 0

  view current(state: CounterState) -> u128
    return state.count

  action increment(state: mut CounterState, delta: u128) -> u128
    by caller
    requires delta > 0
    does
      let next = state.count + delta
      state.count = next
      return next
    emits Incremented(caller, next)
"#
    );

    let ci_yml = r#"name: Zork CI

on:
  push:
  pull_request:

jobs:
  check:
    runs-on: ubuntu-latest
    steps:
      - uses: actions/checkout@v4
      - uses: dtolnay/rust-toolchain@stable
      - name: Install zorkc
        run: cargo install zorkc
      - name: Check contract
        run: zorkc check contract.zork
      - name: Build EVM & Solana targets
        run: zorkc build contract.zork --target all -o out
"#;

    let gitignore = "out/\n*.so\n*.o\n.DS_Store\n";

    let readme = format!(
        r#"# {name}

Smart contract project scaffolded with `zorkc init {name}`.

## Quick Start

```bash
# Static type & Web3 safety checks
zorkc check contract.zork

# Formal verification (requires Z3 in PATH)
zorkc verify contract.zork

# Build for EVM and Solana
zorkc build contract.zork --target all -o out
```

## Included Stdlib Modules (`std/`)

All 15 standard library modules are also embedded directly inside `zorkc` and `zork-lsp`, so `import std::<module>` works even without a local `std/` folder:

- `access`, `autopay`, `dao`, `erc20`, `erc721`, `escrow`, `math`, `multisig`, `ownable`, `pausable`, `reentrancy`, `solana`, `timelock`, `token`, `vesting`
"#
    );

    let files: &[(&Path, &str)] = &[
        (&target_dir.join("contract.zork"), &contract_src),
        (&wf_dir.join("ci.yml"), ci_yml),
        (&target_dir.join(".gitignore"), gitignore),
        (&target_dir.join("README.md"), &readme),
    ];
    for (path, content) in files {
        fs::write(path, content)
            .map_err(|e| format!("failed to write {}: {e}", path.display()))?;
    }
    for (filename, content) in zork_syntax::stdlib::FILES {
        let path = std_dir.join(filename);
        fs::write(&path, content)
            .map_err(|e| format!("failed to write {}: {e}", path.display()))?;
    }
    Ok(())
}

#[derive(Debug, PartialEq, Eq)]
struct BuildOptions<'a> {
    target: &'a str,
    out_dir: &'a str,
    evm_cancun: bool,
    emit_sbf: bool,
    warn_zero_transfer: bool,
}

fn parse_check_args(args: &[String]) -> Result<bool, String> {
    let mut warn_zero_transfer = false;
    for arg in args {
        match arg.as_str() {
            "--warn-zero-transfer" => warn_zero_transfer = true,
            other => {
                return Err(format!("unexpected argument '{other}' for 'zorkc check'"));
            }
        }
    }
    Ok(warn_zero_transfer)
}

fn parse_build_args(args: &[String]) -> Result<BuildOptions<'_>, String> {
    let mut target = "all";
    let mut out_dir = "out";
    let mut evm_cancun = false;
    let mut emit_sbf = false;
    let mut warn_zero_transfer = false;
    let mut i = 0;
    while i < args.len() {
        match args[i].as_str() {
            "--target" => {
                let Some(val) = args.get(i + 1) else {
                    return Err("missing value for '--target' (expected evm|solana|all)".to_string());
                };
                match val.as_str() {
                    "evm" | "solana" | "all" => target = val.as_str(),
                    other => {
                        return Err(format!(
                            "invalid --target '{other}' (expected evm, solana, or all)"
                        ));
                    }
                }
                i += 2;
            }
            "--evm-version" => {
                let Some(val) = args.get(i + 1) else {
                    return Err(
                        "missing value for '--evm-version' (expected shanghai|cancun|osaka)"
                            .to_string(),
                    );
                };
                let Some(ver) = zork_backend_evm::asm::EvmVersion::from_str_name(val) else {
                    return Err(format!(
                        "invalid --evm-version '{val}' (expected shanghai, cancun, or osaka)"
                    ));
                };
                evm_cancun = ver.uses_transient_guard();
                i += 2;
            }
            "-o" => {
                let Some(val) = args.get(i + 1) else {
                    return Err("missing value for '-o' (expected output directory)".to_string());
                };
                out_dir = val.as_str();
                i += 2;
            }
            "--emit-sbf" => {
                emit_sbf = true;
                i += 1;
            }
            "--warn-zero-transfer" => {
                warn_zero_transfer = true;
                i += 1;
            }
            other => {
                return Err(format!("unknown option '{other}' for 'zorkc build'"));
            }
        }
    }
    if emit_sbf && target == "evm" {
        return Err("--emit-sbf requires --target solana or --target all".to_string());
    }
    Ok(BuildOptions {
        target,
        out_dir,
        evm_cancun,
        emit_sbf,
        warn_zero_transfer,
    })
}

fn find_sbf_tool(tool_name: &str) -> Option<PathBuf> {
    if let Some(home) = env::var_os("HOME") {
        let home_path = PathBuf::from(home);
        let preferred = home_path
            .join(".cache/solana/v1.57/platform-tools/llvm/bin")
            .join(tool_name);
        if preferred.is_file() {
            return Some(preferred);
        }
        let solana_cache = home_path.join(".cache/solana");
        if let Ok(entries) = fs::read_dir(&solana_cache) {
            let mut candidates: Vec<PathBuf> = entries
                .filter_map(|e| e.ok().map(|ent| ent.path()))
                .map(|p| p.join("platform-tools/llvm/bin").join(tool_name))
                .filter(|p| p.is_file())
                .collect();
            candidates.sort();
            if let Some(found) = candidates.pop() {
                return Some(found);
            }
        }
    }
    if let Some(path_var) = env::var_os("PATH") {
        for dir in env::split_paths(&path_var) {
            let candidate = dir.join(tool_name);
            if candidate.is_file() {
                return Some(candidate);
            }
        }
    }
    None
}

fn compile_sbf_so(ll_path: &Path, so_path: &Path) -> Result<(), String> {
    let llc = find_sbf_tool("llc").ok_or_else(|| {
        "SBF 'llc' not found (install Solana platform-tools in ~/.cache/solana/)".to_string()
    })?;
    let lld = find_sbf_tool("ld.lld").ok_or_else(|| {
        "SBF 'ld.lld' not found (install Solana platform-tools in ~/.cache/solana/)".to_string()
    })?;

    let stem = ll_path
        .file_stem()
        .and_then(|s| s.to_str())
        .unwrap_or("contract");
    let obj_path = env::temp_dir().join(format!("zorkc_{}_{}.o", stem, process::id()));
    let ld_path = env::temp_dir().join(format!("zorkc_{}_{}_sbfv3.ld", stem, process::id()));
    let sbfv3_ld = r#"PHDRS {
  rodata PT_LOAD FLAGS(4);
  text   PT_LOAD FLAGS(1);
}
SECTIONS {
  . = 0x000000000;
  .rodata : { *(.rodata*) } :rodata
  . = 0x100000000;
  .text   : { *(.text*) } :text
  /DISCARD/ : { *(.dynamic) *(.comment) *(.eh_frame*) *(.note*) }
}
"#;
    fs::write(&ld_path, sbfv3_ld)
        .map_err(|e| format!("failed to write linker script {}: {e}", ld_path.display()))?;

    let llc_out = process::Command::new(&llc)
        .args(["-march=sbf", "-mcpu=v3", "-O2", "-filetype=obj"])
        .arg(ll_path)
        .arg("-o")
        .arg(&obj_path)
        .output()
        .map_err(|e| format!("failed to invoke {}: {e}", llc.display()))?;
    if !llc_out.status.success() {
        let _ = fs::remove_file(&obj_path);
        let _ = fs::remove_file(&ld_path);
        return Err(format!(
            "SBF llc failed:\n{}",
            String::from_utf8_lossy(&llc_out.stderr)
        ));
    }

    let lld_out = process::Command::new(&lld)
        .args(["-z", "notext", "-shared", "-Bsymbolic", "-T"])
        .arg(&ld_path)
        .args(["-e", "entrypoint"])
        .arg(&obj_path)
        .arg("-o")
        .arg(so_path)
        .output()
        .map_err(|e| format!("failed to invoke {}: {e}", lld.display()))?;
    let _ = fs::remove_file(&obj_path);
    let _ = fs::remove_file(&ld_path);
    if !lld_out.status.success() {
        return Err(format!(
            "SBF ld.lld failed:\n{}",
            String::from_utf8_lossy(&lld_out.stderr)
        ));
    }
    Ok(())
}

fn main() {
    let args: Vec<String> = env::args().collect();
    if args.len() < 3 {
        print_usage();
        process::exit(1);
    }

    let cmd = args[1].as_str();
    if cmd == "init" {
        if args.len() != 3 {
            eprintln!("error: expected exactly one project name for 'zorkc init <name>'");
            print_usage();
            process::exit(1);
        }
        let name = &args[2];
        let target_dir = PathBuf::from(name);
        if let Err(err) = init_project(&target_dir, name) {
            eprintln!("error: {err}");
            process::exit(1);
        }
        println!("Initialized Zork project '{}' in {}/", project_contract_name(name), name);
        println!("  contract.zork");
        println!("  std/*.zork ({} modules)", zork_syntax::stdlib::FILES.len());
        println!("  .github/workflows/ci.yml");
        println!("  .gitignore");
        println!("  README.md");
        return;
    }
    if !matches!(cmd, "check" | "verify" | "build" | "fmt") {
        eprintln!("error: unknown command '{cmd}'");
        print_usage();
        process::exit(1);
    }

    // Allow `--warn-zero-transfer` before or after `<file.zork>` for `check` and `build`.
    let (file, rest_args, leading_warn_zero) =
        if matches!(cmd, "check" | "build") && args[2] == "--warn-zero-transfer" {
            let Some(f) = args.get(3) else {
                print_usage();
                process::exit(1);
            };
            (f, &args[4..], true)
        } else {
            (&args[2], &args[3..], false)
        };

    let (build_opts, warn_zero_transfer) = match cmd {
        "build" => match parse_build_args(rest_args) {
            Ok(mut opts) => {
                if leading_warn_zero {
                    opts.warn_zero_transfer = true;
                }
                let warn = opts.warn_zero_transfer;
                (Some(opts), warn)
            }
            Err(err) => {
                eprintln!("error: {err}");
                process::exit(1);
            }
        },
        "check" => match parse_check_args(rest_args) {
            Ok(warn) => (None, leading_warn_zero || warn),
            Err(err) => {
                eprintln!("error: {err}");
                process::exit(1);
            }
        },
        _ => {
            if !rest_args.is_empty() {
                eprintln!(
                    "error: unexpected argument '{}' for 'zorkc {cmd}'",
                    rest_args[0]
                );
                process::exit(1);
            }
            (None, false)
        }
    };

    let source = match fs::read_to_string(file) {
        Ok(s) => s,
        Err(e) => {
            eprintln!("error: failed to read {file}: {e}");
            process::exit(1);
        }
    };

    if cmd == "fmt" {
        print!("{}", zork_fmt::format_source(&source));
        return;
    }

    let mut program = match zork_syntax::parse_source(&source) {
        Ok(p) => p,
        Err(d) => {
            eprintln!("error [{}]: {} (bytes {}..{})", d.code, d.message, d.span.start, d.span.end);
            process::exit(1);
        }
    };

    // Recursively resolve, check, and merge all imported modules into the caller's scope
    let mut visited = HashSet::new();
    let main_path = Path::new(file);
    if let Ok(canon) = main_path.canonicalize() {
        visited.insert(canon);
    }
    let mut imported_contracts = Vec::new();
    load_imports_recursive(&program.imports, main_path, &mut visited, &mut imported_contracts);
    if !imported_contracts.is_empty() {
        for contract in &mut program.contracts {
            zork_checker::merge_imported_contracts(contract, &imported_contracts);
        }
    }

    let mirs = match zork_checker::check_program(&program) {
        Ok(m) => m,
        Err(diags) => {
            for d in diags {
                eprintln!("error [{}]: {} (bytes {}..{})", d.code, d.message, d.span.start, d.span.end);
            }
            process::exit(1);
        }
    };
    for w in zork_checker::check_metadata_warnings(&program) {
        eprintln!("warning [{}]: {} (bytes {}..{})", w.code, w.message, w.span.start, w.span.end);
    }
    if warn_zero_transfer {
        for w in zork_checker::check_zero_transfer_warnings(&program) {
            eprintln!("warning [{}]: {} (bytes {}..{})", w.code, w.message, w.span.start, w.span.end);
        }
    }

    match cmd {
        "check" => {
            for mir in &mirs {
                let entities = mir.metadata.records.iter().filter(|r| !r.is_resource).count();
                let resources = mir.metadata.records.iter().filter(|r| r.is_resource).count();
                let actions = mir.functions.iter().filter(|f| f.is_action).count();
                println!(
                    "OK: {} (entities: {}, resources: {}, actions: {}, invariants: {})",
                    mir.name,
                    entities,
                    resources,
                    actions,
                    mir.metadata.invariants.len()
                );
            }
        }
        "verify" => {
            for mir in &mirs {
                match zork_verify::verify_mir_module(mir) {
                    zork_verify::VerifyOutcome::Proved => {
                        println!(
                            "VERIFIED: {} ({} invariants proved with Z3)",
                            mir.name,
                            mir.metadata.invariants.len()
                        );
                    }
                    zork_verify::VerifyOutcome::Counterexample(ce) => {
                        eprintln!("FAILED: {} counterexample:\n{}", mir.name, ce);
                        process::exit(1);
                    }
                    zork_verify::VerifyOutcome::Unknown(reason) => {
                        eprintln!("UNKNOWN: {} verification inconclusive:\n{}", mir.name, reason);
                        process::exit(1);
                    }
                    zork_verify::VerifyOutcome::SolverUnavailable => {
                        eprintln!("WARN: z3 not found in PATH; skipping SMT proof");
                    }
                }
            }
        }
        "build" => {
            let opts = build_opts.expect("build options parsed");
            let target = opts.target;
            let out_dir = opts.out_dir;
            let evm_cancun = opts.evm_cancun;
            let emit_sbf = opts.emit_sbf;
            // Pre-validate every contract for target backends before creating output dir or
            // writing any artifact so `--target all` fails atomically without partial files.
            if target == "evm" || target == "all" {
                for mir in &mirs {
                    if let Err(e) = zork_backend_evm::validate_evm_mir(mir) {
                        eprintln!("error: {e}");
                        process::exit(1);
                    }
                }
            }
            if target == "solana" || target == "all" {
                for mir in &mirs {
                    if let Err(e) = zork_backend_solana::validate_solana_mir(mir) {
                        eprintln!("error: {e}");
                        process::exit(1);
                    }
                }
            }
            if let Err(e) = fs::create_dir_all(out_dir) {
                eprintln!("error: failed to create output directory '{out_dir}': {e}");
                process::exit(1);
            }
            for mir in &mirs {
                let stem = mir.name.to_lowercase();
                if target == "evm" || target == "all" {
                    let yul = zork_backend_evm::emit_yul_from_mir_with_options(mir, evm_cancun);
                    let abi = zork_backend_evm::emit_abi_json_from_mir(mir);
                    let hex = zork_backend_evm::asm::assemble_mir_to_evm_hex_with_options(mir, evm_cancun);
                    let yul_path = Path::new(out_dir).join(format!("{stem}.yul"));
                    let abi_path = Path::new(out_dir).join(format!("{stem}.abi.json"));
                    let bin_path = Path::new(out_dir).join(format!("{stem}.bin"));
                    fs::write(&yul_path, yul).unwrap();
                    fs::write(&abi_path, abi).unwrap();
                    fs::write(&bin_path, &hex).unwrap();
                    println!(
                        "EVM:    {}/{}.bin ({} bytes, native asm) + {}.yul + {}.abi.json",
                        out_dir,
                        stem,
                        hex.len() / 2,
                        stem,
                        stem
                    );
                }
                if target == "solana" || target == "all" {
                    let ll = zork_backend_solana::emit_llvm_ir_from_mir(mir);
                    let idl = zork_backend_solana::emit_idl_json_from_mir(mir);
                    let sbf_rs = zork_backend_solana::emit_sbf_rust_crate(mir);
                    let ll_path = Path::new(out_dir).join(format!("{stem}.ll"));
                    fs::write(&ll_path, ll).unwrap();
                    fs::write(Path::new(out_dir).join(format!("{stem}.idl.json")), idl).unwrap();
                    fs::write(Path::new(out_dir).join(format!("{stem}.rs")), sbf_rs).unwrap();
                    println!("SOLANA: {}/{}.ll + {}.idl.json + {}.rs (MIR)", out_dir, stem, stem, stem);
                    if emit_sbf {
                        let v3_ll = zork_backend_solana::emit_llvm_ir_sbf_v3_from_mir(mir);
                        let v3_ll_path =
                            env::temp_dir().join(format!("zorkc_{}_{}_v3.ll", stem, process::id()));
                        fs::write(&v3_ll_path, v3_ll).unwrap();
                        let so_path = Path::new(out_dir).join(format!("{stem}.so"));
                        let res = compile_sbf_so(&v3_ll_path, &so_path);
                        let _ = fs::remove_file(&v3_ll_path);
                        if let Err(e) = res {
                            eprintln!("error: {e}");
                            process::exit(1);
                        }
                        println!("SOLANA: {}/{}.so (SBPF v3 ELF)", out_dir, stem);
                    }
                }
            }
        }
        other => {
            eprintln!("error: unknown command '{other}'");
            process::exit(1);
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn s(items: &[&str]) -> Vec<String> {
        items.iter().map(|x| (*x).to_string()).collect()
    }

    #[test]
    fn parses_valid_build_flags() {
        assert_eq!(
            parse_build_args(&[]).unwrap(),
            BuildOptions {
                target: "all",
                out_dir: "out",
                evm_cancun: false,
                emit_sbf: false,
                warn_zero_transfer: false,
            }
        );
        assert_eq!(
            parse_build_args(&s(&["--target", "evm", "--evm-version", "cancun", "--warn-zero-transfer", "-o", "dist"]))
                .unwrap(),
            BuildOptions {
                target: "evm",
                out_dir: "dist",
                evm_cancun: true,
                emit_sbf: false,
                warn_zero_transfer: true,
            }
        );
        assert_eq!(
            parse_build_args(&s(&["--target", "solana", "--emit-sbf"])).unwrap(),
            BuildOptions {
                target: "solana",
                out_dir: "out",
                evm_cancun: false,
                emit_sbf: true,
                warn_zero_transfer: false,
            }
        );
        assert!(!parse_check_args(&[]).unwrap());
        assert!(parse_check_args(&s(&["--warn-zero-transfer"])).unwrap());
        assert!(parse_check_args(&s(&["--bogus"])).is_err());
        assert!(
            !parse_build_args(&s(&["--evm-version", "Shanghai"]))
                .unwrap()
                .evm_cancun
        );
        assert!(
            parse_build_args(&s(&["--evm-version", "osaka"]))
                .unwrap()
                .evm_cancun
        );
    }

    #[test]
    fn rejects_invalid_or_unknown_build_flags() {
        assert!(parse_build_args(&s(&["--target", "wasm"])).is_err());
        assert!(parse_build_args(&s(&["--target"])).is_err());
        assert!(parse_build_args(&s(&["--evm-version", "london"])).is_err());
        assert!(parse_build_args(&s(&["--evm-version"])).is_err());
        assert!(parse_build_args(&s(&["-o"])).is_err());
        assert!(parse_build_args(&s(&["--unknown-flag"])).is_err());
        assert!(parse_build_args(&s(&["extra-positional"])).is_err());
        assert!(parse_build_args(&s(&["--target", "evm", "--emit-sbf"])).is_err());
    }

    #[test]
    fn init_scaffolds_valid_project() {
        assert_eq!(project_contract_name("my-token"), "MyToken");
        assert_eq!(project_contract_name("hello_world"), "HelloWorld");
        assert_eq!(project_contract_name("123app"), "C123app");
        assert_eq!(project_contract_name("///"), "Starter");

        let tmp = env::temp_dir().join(format!("zorkc_init_test_{}", process::id()));
        let _ = fs::remove_dir_all(&tmp);

        init_project(&tmp, "demo-counter").expect("init_project should succeed");
        assert!(tmp.join("contract.zork").is_file());
        assert!(tmp.join("std/math.zork").is_file());
        assert!(tmp.join("std/token.zork").is_file());
        assert!(tmp.join("std/erc20.zork").is_file());
        assert!(tmp.join("std/solana.zork").is_file());
        assert!(tmp.join(".github/workflows/ci.yml").is_file());
        assert!(tmp.join(".gitignore").is_file());
        assert!(tmp.join("README.md").is_file());

        // Second init into non-empty directory must fail
        assert!(init_project(&tmp, "demo-counter").is_err());

        // Generated contract.zork must pass parse, check, and EVM native build
        let contract_path = tmp.join("contract.zork");
        let src = fs::read_to_string(&contract_path).unwrap();
        let mut prog = zork_syntax::parse_source(&src).expect("parse scaffolded contract");
        let mut visited = HashSet::new();
        visited.insert(contract_path.canonicalize().unwrap());
        let mut imported = Vec::new();
        load_imports_recursive(&prog.imports, &contract_path, &mut visited, &mut imported);
        for c in &mut prog.contracts {
            zork_checker::merge_imported_contracts(c, &imported);
        }
        let mirs = zork_checker::check_program(&prog).expect("check scaffolded contract");
        let hex = zork_backend_evm::asm::assemble_mir_to_evm_hex(&mirs[0]);
        assert!(!hex.is_empty(), "scaffolded contract should compile to EVM bytecode");

        let _ = fs::remove_dir_all(&tmp);
    }

    #[test]
    fn local_and_embedded_imports_resolve_and_override() {
        let tmp = env::temp_dir().join(format!("zorkc_import_test_{}", process::id()));
        let _ = fs::remove_dir_all(&tmp);
        let sub_dir = tmp.join("sub");
        let std_dir = tmp.join("std");
        fs::create_dir_all(&sub_dir).unwrap();

        // 1. Sibling local import + nested import + embedded std import (no local std/)
        fs::write(
            sub_dir.join("leaf.zork"),
            "contract Leaf\n  version 1\n  helper double_val(x: u128) -> u128\n    return x * 2\n",
        )
        .unwrap();
        fs::write(
            tmp.join("mid.zork"),
            "import sub::leaf\ncontract Mid\n  version 1\n  helper quad_val(x: u128) -> u128\n    return double_val(double_val(x))\n",
        )
        .unwrap();
        let main_path = tmp.join("main.zork");
        let main_src = "import mid\nimport std::math\ncontract Main\n  version 1\n  singleton entity S\n    v: u128 = 0\n  action run(s: mut S, a: u128) -> u128\n    by anyone\n    does\n      let r = clamp(quad_val(a), 0, 100)\n      s.v = r\n      return r\n";
        fs::write(&main_path, main_src).unwrap();

        let mut prog = zork_syntax::parse_source(main_src).unwrap();
        let mut visited = HashSet::new();
        visited.insert(main_path.canonicalize().unwrap());
        let mut imported = Vec::new();
        load_imports_recursive(&prog.imports, &main_path, &mut visited, &mut imported);
        for c in &mut prog.contracts {
            zork_checker::merge_imported_contracts(c, &imported);
        }
        let mirs = zork_checker::check_program(&prog).expect("local + nested + embedded std import");
        assert_eq!(mirs.len(), 1);

        // 2. Local std/math.zork override takes precedence over embedded std::math
        fs::create_dir_all(&std_dir).unwrap();
        fs::write(
            std_dir.join("math.zork"),
            "contract CustomMath\n  version 9\n  helper custom_override(x: u128) -> u128\n    return x + 1\n",
        )
        .unwrap();
        let resolved = resolve_import_path("std::math", &main_path).expect("local override found");
        assert_eq!(resolved, std_dir.join("math.zork"));

        let _ = fs::remove_dir_all(&tmp);
    }
}
