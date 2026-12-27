#!/usr/bin/env python3
"""Live Agave 4.4.2 Solana conformance test for bitwise operators and match statements.

Tests BOTH `.ll` (standalone SBPF v3 ELF via --emit-sbf) and `.rs` (cargo-build-sbf)
when cargo-build-sbf is available.
"""

import base64
import json
import os
import shutil
import struct
import subprocess
import sys
import tempfile
import time
import urllib.request
from pathlib import Path

from nacl.signing import SigningKey

ROOT = Path(__file__).resolve().parents[2]
CONTRACT = ROOT / "examples" / "conformance" / "bitwise_match.zork"

HOME = os.path.expanduser("~")
SOLANA_BIN = os.path.join(HOME, ".local", "share", "solana", "install", "active_release", "bin")
SOLANA_CLI = os.path.join(SOLANA_BIN, "solana")
SOLANA_KEYGEN = os.path.join(SOLANA_BIN, "solana-keygen")
SOLANA_VALIDATOR = os.path.join(SOLANA_BIN, "solana-test-validator")
CARGO_BUILD_SBF = os.path.join(SOLANA_BIN, "cargo-build-sbf")

RPC_PORT = 18917
FAUCET_PORT = 19917
RPC_URL = f"http://127.0.0.1:{RPC_PORT}"

MASK_U128 = (1 << 128) - 1
B58_ALPHABET = b"123456789ABCDEFGHJKLMNPQRSTUVWXYZabcdefghijkmnopqrstuvwxyz"
B58_MAP = {c: i for i, c in enumerate(B58_ALPHABET)}


def b58encode(b: bytes) -> str:
    n = int.from_bytes(b, "big")
    out = bytearray()
    while n > 0:
        n, r = divmod(n, 58)
        out.append(B58_ALPHABET[r])
    for byte in b:
        if byte == 0:
            out.append(B58_ALPHABET[0])
        else:
            break
    return bytes(reversed(out)).decode()


def b58decode(s: str) -> bytes:
    n = 0
    for ch in s.encode():
        n = n * 58 + B58_MAP[ch]
    b = n.to_bytes((n.bit_length() + 7) // 8, "big") if n else b""
    pad = 0
    for ch in s:
        if ch == "1":
            pad += 1
        else:
            break
    return b"\x00" * pad + b


def compact_u16(n: int) -> bytes:
    out = bytearray()
    while True:
        elem = n & 0x7F
        n >>= 7
        if n == 0:
            out.append(elem)
            return bytes(out)
        out.append(elem | 0x80)


def rpc(method, params=None):
    req = urllib.request.Request(
        RPC_URL,
        data=json.dumps({"jsonrpc": "2.0", "id": 1, "method": method, "params": params or []}).encode(),
        headers={"Content-Type": "application/json"},
    )
    with urllib.request.urlopen(req, timeout=20) as resp:
        body = json.loads(resp.read().decode())
    if "error" in body:
        raise RuntimeError(f"RPC {method} error: {body['error']}")
    return body["result"]


def load_keypair(path: str) -> tuple[SigningKey, bytes]:
    raw = bytes(json.loads(Path(path).read_text()))
    sk = SigningKey(raw[:32])
    return sk, raw[32:]


def wait_for_validator():
    for _ in range(100):
        try:
            rpc("getHealth")
            return
        except Exception:
            time.sleep(0.2)
    raise RuntimeError("solana-test-validator did not become ready")


def u128_le(v: int) -> bytes:
    return (v & MASK_U128).to_bytes(16, "little")


def send_tx(payer_sk, payer_pk, program_pk, state_pk, ix_data: bytes, writable_state=True, sign_extra=None):
    bh = b58decode(rpc("getLatestBlockhash", [{"commitment": "confirmed"}])["value"]["blockhash"])
    signers = [(payer_sk, payer_pk)]
    if sign_extra:
        signers.extend(sign_extra)
    accounts = [payer_pk, state_pk, program_pk]
    header = bytes([len(signers), 0, 1])  # num_req_sigs, num_ro_signed, num_ro_unsigned
    msg = bytearray(header)
    msg += compact_u16(len(accounts))
    for pk in accounts:
        msg += pk
    msg += bh
    # 1 instruction calling program_idx=2 with account_idxs=[1 (state), 0 (payer/signer)]
    msg += compact_u16(1)
    msg += bytes([2])
    msg += compact_u16(2)
    msg += bytes([1, 0])
    msg += compact_u16(len(ix_data))
    msg += ix_data

    tx = bytearray(compact_u16(len(signers)))
    for sk, _ in signers:
        tx += sk.sign(bytes(msg)).signature
    tx += msg
    tx_b64 = base64.b64encode(bytes(tx)).decode()

    sim = rpc("simulateTransaction", [tx_b64, {"encoding": "base64", "sigVerify": False, "commitment": "confirmed"}])
    sim_err = sim["value"]["err"]
    sim_ret = sim["value"].get("returnData")
    ret_bytes = base64.b64decode(sim_ret["data"][0]) if sim_ret and sim_ret.get("data") else b""
    if sim_err is not None:
        raise AssertionError(f"tx sim failed: err={sim_err} logs={sim['value'].get('logs', [])}")

    sig = rpc("sendTransaction", [tx_b64, {"encoding": "base64", "skipPreflight": True, "preflightCommitment": "confirmed"}])
    for _ in range(100):
        st = rpc("getSignatureStatuses", [[sig], {"searchTransactionHistory": True}])["value"][0]
        if st is not None:
            if st.get("err") is not None:
                tx_info = rpc("getTransaction", [sig, {"encoding": "json", "commitment": "confirmed", "maxSupportedTransactionVersion": 0}])
                logs = (tx_info or {}).get("meta", {}).get("logMessages", [])
                raise AssertionError(f"tx failed: err={st['err']} logs={logs}")
            if st.get("confirmationStatus") in ("confirmed", "finalized"):
                return ret_bytes
        time.sleep(0.1)
    raise RuntimeError(f"tx {sig} confirmation timed out")


def create_state_account(payer_path: str, program_id: str, state_kp: str, space: int = 4096):
    payer_sk, payer_pk = load_keypair(payer_path)
    state_sk, state_pk = load_keypair(state_kp)
    prog_pk = b58decode(program_id)
    sys_pk = bytes(32)
    lamports = rpc("getMinimumBalanceForRentExemption", [space])
    bh = b58decode(rpc("getLatestBlockhash", [{"commitment": "confirmed"}])["value"]["blockhash"])
    # System CreateAccount ix (index 0, u32 LE) + lamports (u64) + space (u64) + owner (32B)
    ix_data = struct.pack("<IQQ", 0, lamports, space) + prog_pk
    accounts = [payer_pk, state_pk, sys_pk]
    msg = bytearray(bytes([2, 0, 1]))
    msg += compact_u16(len(accounts))
    for pk in accounts:
        msg += pk
    msg += bh
    msg += compact_u16(1)
    msg += bytes([2])
    msg += compact_u16(2)
    msg += bytes([0, 1])
    msg += compact_u16(len(ix_data))
    msg += ix_data
    tx = bytearray(compact_u16(2))
    tx += payer_sk.sign(bytes(msg)).signature
    tx += state_sk.sign(bytes(msg)).signature
    tx += msg
    sig = rpc("sendTransaction", [base64.b64encode(bytes(tx)).decode(), {"encoding": "base64", "skipPreflight": True}])
    for _ in range(80):
        st = rpc("getSignatureStatuses", [[sig], {"searchTransactionHistory": True}])["value"][0]
        if st is not None:
            if st.get("err") is not None:
                raise RuntimeError(f"create_state_account failed: {st['err']}")
            return state_pk
        time.sleep(0.1)
    raise RuntimeError("create_state_account timed out")


def deploy_program(payer_path: str, so_path: str, kp_path: str) -> str:
    r = subprocess.run(
        [SOLANA_CLI, "--url", RPC_URL, "--keypair", payer_path, "program", "deploy", so_path, "--program-id", kp_path],
        capture_output=True, text=True,
    )
    if r.returncode != 0:
        raise RuntimeError(f"deploy failed ({so_path}):\nSTDOUT: {r.stdout}\nSTDERR: {r.stderr}")
    _, pk = load_keypair(kp_path)
    return b58encode(pk)


def build_rust_so(rs_path: Path, out_dir: Path) -> Path:
    crate = out_dir / "rs_crate"
    src = crate / "src"
    src.mkdir(parents=True, exist_ok=True)
    (crate / "Cargo.toml").write_text(
        '[package]\nname = "bitwise_match_sbf"\nversion = "0.1.0"\nedition = "2021"\n\n'
        '[lib]\ncrate-type = ["cdylib"]\n\n[dependencies]\n'
    )
    shutil.copy2(rs_path, src / "lib.rs")
    subprocess.run([CARGO_BUILD_SBF, "--manifest-path", str(crate / "Cargo.toml")], check=True, capture_output=True, text=True)
    return crate / "target" / "deploy" / "bitwise_match_sbf.so"


def run_suite(label, payer_sk, payer_pk, program_pk, state_pk, disc):
    passed = failed = 0

    def check(name, got, want):
        nonlocal passed, failed
        if got == want:
            print(f"  [PASS] {label} :: {name} = {hex(got)}")
            passed += 1
        else:
            print(f"  [FAIL] {label} :: {name}: got {hex(got)} ({got}), want {hex(want)} ({want})")
            failed += 1

    def call_u128(name, args=b""):
        ret = send_tx(payer_sk, payer_pk, program_pk, state_pk, bytes([disc[name]]) + args)
        return int.from_bytes(ret[:16], "little") if len(ret) >= 16 else (int.from_bytes(ret, "little") if ret else -1)

    def get_last():
        return call_u128("get_last")

    def get_mode():
        return call_u128("get_mode_code")

    def get_flag():
        return call_u128("get_flag")

    # Init
    send_tx(payer_sk, payer_pk, program_pk, state_pk, bytes([disc["init"]]))
    check("init get_last == 0", get_last(), 0)

    # Bitwise AND / OR / XOR
    call_u128("bit_and", u128_le(0xFF0F) + u128_le(0x0FFF))
    check("bit_and(0xff0f, 0x0fff)", get_last(), 0x0F0F)
    call_u128("bit_or", u128_le(0xF000) + u128_le(0x000F))
    check("bit_or(0xf000, 0x000f)", get_last(), 0xF00F)
    call_u128("bit_xor", u128_le(0xAAAA) + u128_le(0xFFFF))
    check("bit_xor(0xaaaa, 0xffff)", get_last(), 0x5555)

    # Bitwise NOT
    r0 = call_u128("bit_not", u128_le(0))
    check("ret bit_not(0) == MASK_U128", r0, MASK_U128)
    check("state bit_not(0) == MASK_U128", get_last(), MASK_U128)
    call_u128("bit_not", u128_le(0xF0F0))
    check("bit_not(0xf0f0)", get_last(), MASK_U128 ^ 0xF0F0)
    call_u128("bit_not_zero_assign")
    check("bit_not_zero_assign() == MASK_U128", get_last(), MASK_U128)
    check("bit_not_zero_return() == MASK_U128", call_u128("bit_not_zero_return"), MASK_U128)
    call_u128("bit_shl_lit", u128_le(128))
    check("bit_shl_lit(128) == 0", get_last(), 0)
    call_u128("bit_shl_lit", u128_le(127))
    check("bit_shl_lit(127) == 1<<127", get_last(), 1 << 127)

    # Shifts (normal + edge cases >= 128 and >= 256)
    call_u128("bit_shl", u128_le(1) + u128_le(0))
    check("bit_shl(1, 0)", get_last(), 1)
    call_u128("bit_shl", u128_le(1) + u128_le(127))
    check("bit_shl(1, 127)", get_last(), 1 << 127)
    call_u128("bit_shl", u128_le(1) + u128_le(128))
    check("bit_shl(1, 128) == 0", get_last(), 0)
    call_u128("bit_shl", u128_le(1) + u128_le(255))
    check("bit_shl(1, 255) == 0", get_last(), 0)
    call_u128("bit_shl", u128_le(1) + u128_le(256))
    check("bit_shl(1, 256) == 0", get_last(), 0)
    call_u128("bit_shl", u128_le(0xFF) + u128_le(124))
    check("bit_shl(0xff, 124) masked", get_last(), (0xFF << 124) & MASK_U128)

    call_u128("bit_shr", u128_le(1 << 127) + u128_le(127))
    check("bit_shr(1<<127, 127)", get_last(), 1)
    call_u128("bit_shr", u128_le(MASK_U128) + u128_le(128))
    check("bit_shr(MASK_U128, 128) == 0", get_last(), 0)
    call_u128("bit_shr", u128_le(MASK_U128) + u128_le(255))
    check("bit_shr(MASK_U128, 255) == 0", get_last(), 0)
    call_u128("bit_shr", u128_le(MASK_U128) + u128_le(256))
    check("bit_shr(MASK_U128, 256) == 0", get_last(), 0)

    # Precedence
    a, b, c = 5, 10, 7
    want_prec = a | (b ^ (c & (a + 1)))
    call_u128("bit_precedence", u128_le(a) + u128_le(b) + u128_le(c))
    check("bit_precedence(5, 10, 7)", get_last(), want_prec)

    # Match enum (Solana scalar wire ABI: 16-byte LE)
    for m, want in [(0, 10), (1, 20), (2, 30), (9, 99)]:
        ret = call_u128("match_enum", u128_le(m))
        check(f"ret match_enum({m})", ret, want)
        check(f"state match_enum({m})", get_mode(), want)

    # Match int
    for code, want in [(0, 100), (1, 200), (42, 420), (77, 999)]:
        call_u128("match_int", u128_le(code))
        check(f"match_int({code})", get_last(), want)

    # Match bool (Solana scalar wire ABI: 16-byte LE)
    call_u128("match_bool", u128_le(1))
    check("match_bool(true) flag", get_flag(), 1)
    check("match_bool(true) last", get_last(), 1)
    call_u128("match_bool", u128_le(0))
    check("match_bool(false) flag", get_flag(), 0)
    check("match_bool(false) last", get_last(), 0)

    # Match fallthrough
    for code, want in [(1, 11), (2, 22), (99, 33)]:
        call_u128("match_fallthrough", u128_le(code))
        check(f"match_fallthrough({code})", get_last(), want)

    # Match no wildcard
    for code, want in [(1, 111), (2, 222), (99, 5)]:
        call_u128("match_no_wildcard", u128_le(code))
        check(f"match_no_wildcard({code})", get_last(), want)

    return passed, failed


def main():
    with tempfile.TemporaryDirectory() as td:
        td_path = Path(td)
        out_dir = td_path / "out"
        out_dir.mkdir()
        subprocess.run(
            ["cargo", "run", "-q", "-p", "zorkc", "--", "build", str(CONTRACT), "--target", "solana", "--emit-sbf", "-o", str(out_dir)],
            cwd=ROOT, check=True,
        )
        idl = json.loads((out_dir / "bitwiseandmatch.idl.json").read_text())
        disc = {ix["name"]: ix["discriminant"] for ix in idl["instructions"]}

        ll_so = out_dir / "bitwiseandmatch.so"
        backends = [("solana_ll", ll_so)]
        if os.path.exists(CARGO_BUILD_SBF):
            rs_so = build_rust_so(out_dir / "bitwiseandmatch.rs", td_path)
            backends.append(("solana_rs", rs_so))

        ledger = td_path / "ledger"
        payer_kp = str(td_path / "payer.json")
        subprocess.run([SOLANA_KEYGEN, "new", "--no-bip39-passphrase", "--force", "-o", payer_kp], check=True, capture_output=True)

        val = subprocess.Popen(
            [SOLANA_VALIDATOR, "--ledger", str(ledger), "--rpc-port", str(RPC_PORT), "--faucet-port", str(FAUCET_PORT), "--reset", "--quiet"],
            stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL,
        )
        try:
            wait_for_validator()
            subprocess.run([SOLANA_CLI, "--url", RPC_URL, "airdrop", "10", payer_kp], check=True, capture_output=True)
            payer_sk, payer_pk = load_keypair(payer_kp)

            total_p = total_f = 0
            for label, so_path in backends:
                print(f"\n=== Agave 4.4.2 Solana: {label} ===")
                prog_kp = str(td_path / f"{label}_prog.json")
                state_kp = str(td_path / f"{label}_state.json")
                subprocess.run([SOLANA_KEYGEN, "new", "--no-bip39-passphrase", "--force", "-o", prog_kp], check=True, capture_output=True)
                subprocess.run([SOLANA_KEYGEN, "new", "--no-bip39-passphrase", "--force", "-o", state_kp], check=True, capture_output=True)
                prog_id = deploy_program(payer_kp, str(so_path), prog_kp)
                state_pk = create_state_account(payer_kp, prog_id, state_kp)
                p, f = run_suite(label, payer_sk, payer_pk, b58decode(prog_id), state_pk, disc)
                total_p += p
                total_f += f

            print(f"\nTOTAL SOLANA: {total_p}/{total_p + total_f} passed ({total_f} failed)")
            sys.exit(0 if total_f == 0 else 1)
        finally:
            val.terminate()
            val.wait(timeout=10)


if __name__ == "__main__":
    main()
