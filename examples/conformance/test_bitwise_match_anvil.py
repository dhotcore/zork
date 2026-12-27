#!/usr/bin/env python3
"""Live Anvil EVM conformance test for bitwise operators and match statements."""

import json
import os
import shutil
import subprocess
import sys
import tempfile
import time
import urllib.request
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
CONTRACT = ROOT / "examples" / "conformance" / "bitwise_match.zork"
PK = "0xac0974bec39a17e36ba4a6b4d238ff944bacb478cbed5efcae784d7bf4f2ff80"
OWNER = "0xf39Fd6e51aad88F6F4ce6aB8827279cffFb92266"
RPC_PORT = 8597
RPC_URL = f"http://127.0.0.1:{RPC_PORT}"

MASK_U128 = (1 << 128) - 1
MASK_U256 = (1 << 256) - 1


def rpc(method, params=None):
    req = urllib.request.Request(
        RPC_URL,
        data=json.dumps({"jsonrpc": "2.0", "id": 1, "method": method, "params": params or []}).encode(),
        headers={"Content-Type": "application/json"},
    )
    with urllib.request.urlopen(req, timeout=10) as resp:
        body = json.loads(resp.read().decode())
    if "error" in body:
        raise RuntimeError(f"RPC {method} error: {body['error']}")
    return body["result"]


def wait_for_rpc():
    for _ in range(50):
        try:
            rpc("eth_blockNumber")
            return
        except Exception:
            time.sleep(0.1)
    raise RuntimeError("Anvil RPC did not become ready")


def cast_send(addr, sig, *args):
    cmd = ["cast", "send", "--rpc-url", RPC_URL, "--private-key", PK, "--json", addr, sig, *map(str, args)]
    r = subprocess.run(cmd, capture_output=True, text=True)
    if r.returncode != 0:
        raise AssertionError(f"cast send failed ({sig} {args}): {r.stderr.strip() or r.stdout.strip()}")
    return json.loads(r.stdout)


def cast_call_u256(addr, sig, *args):
    cmd = ["cast", "call", "--rpc-url", RPC_URL, addr, sig, *map(str, args)]
    r = subprocess.run(cmd, capture_output=True, text=True)
    if r.returncode != 0:
        raise AssertionError(f"cast call failed ({sig} {args}): {r.stderr.strip() or r.stdout.strip()}")
    out = r.stdout.strip().splitlines()[-1].strip()
    if out == "true":
        return 1
    if out == "false":
        return 0
    return int(out, 16) if out.startswith("0x") else int(out.split()[0])


def deploy_bin(hex_code):
    if not hex_code.startswith("0x"):
        hex_code = "0x" + hex_code
    cmd = ["cast", "send", "--rpc-url", RPC_URL, "--private-key", PK, "--json", "--create", hex_code]
    r = subprocess.run(cmd, capture_output=True, text=True)
    if r.returncode != 0:
        raise AssertionError(f"deploy failed: {r.stderr.strip() or r.stdout.strip()}")
    return json.loads(r.stdout)["contractAddress"]


def run_suite(label, addr):
    passed = 0
    failed = 0

    def check(name, got, want):
        nonlocal passed, failed
        if got == want:
            print(f"  [PASS] {label} :: {name} = {hex(got)}")
            passed += 1
        else:
            print(f"  [FAIL] {label} :: {name}: got {hex(got)} ({got}), want {hex(want)} ({want})")
            failed += 1

    def tx_and_check_last(name, sig, args, want):
        cast_send(addr, sig, *args)
        check(name, cast_call_u256(addr, "get_last()(uint128)"), want)

    # Bitwise AND / OR / XOR
    tx_and_check_last("bit_and(0xff0f, 0x0fff)", "bit_and(uint128,uint128)", [0xFF0F, 0x0FFF], 0x0F0F)
    tx_and_check_last("bit_or(0xf000, 0x000f)", "bit_or(uint128,uint128)", [0xF000, 0x000F], 0xF00F)
    tx_and_check_last("bit_xor(0xaaaa, 0xffff)", "bit_xor(uint128,uint128)", [0xAAAA, 0xFFFF], 0x5555)

    # Bitwise NOT (u128 parity: ~0 == 2^128 - 1, NOT 2^256 - 1)
    ret_not0 = cast_call_u256(addr, "bit_not(uint128)(uint128)", 0)
    check("call bit_not(0) == MASK_U128", ret_not0, MASK_U128)
    tx_and_check_last("tx bit_not(0) == MASK_U128", "bit_not(uint128)", [0], MASK_U128)
    tx_and_check_last("tx bit_not(0xf0f0) == MASK_U128^0xf0f0", "bit_not(uint128)", [0xF0F0], MASK_U128 ^ 0xF0F0)
    tx_and_check_last("tx bit_not_zero_assign() == MASK_U128", "bit_not_zero_assign()", [], MASK_U128)
    check("call bit_not_zero_return() == MASK_U128", cast_call_u256(addr, "bit_not_zero_return()(uint128)"), MASK_U128)
    tx_and_check_last("bit_shl_lit(128) == 0", "bit_shl_lit(uint128)", [128], 0)
    tx_and_check_last("bit_shl_lit(127) == 1<<127", "bit_shl_lit(uint128)", [127], 1 << 127)

    # Shifts (normal + edge cases >= 128 and >= 256)
    tx_and_check_last("bit_shl(1, 0)", "bit_shl(uint128,uint128)", [1, 0], 1)
    tx_and_check_last("bit_shl(1, 127)", "bit_shl(uint128,uint128)", [1, 127], 1 << 127)
    tx_and_check_last("bit_shl(1, 128) == 0", "bit_shl(uint128,uint128)", [1, 128], 0)
    tx_and_check_last("bit_shl(1, 255) == 0", "bit_shl(uint128,uint128)", [1, 255], 0)
    tx_and_check_last("bit_shl(1, 256) == 0", "bit_shl(uint128,uint128)", [1, 256], 0)
    tx_and_check_last("bit_shl(0xff, 124) masked", "bit_shl(uint128,uint128)", [0xFF, 124], (0xFF << 124) & MASK_U128)

    tx_and_check_last("bit_shr(1<<127, 127)", "bit_shr(uint128,uint128)", [1 << 127, 127], 1)
    tx_and_check_last("bit_shr(MASK_U128, 128) == 0", "bit_shr(uint128,uint128)", [MASK_U128, 128], 0)
    tx_and_check_last("bit_shr(MASK_U128, 255) == 0", "bit_shr(uint128,uint128)", [MASK_U128, 255], 0)
    tx_and_check_last("bit_shr(MASK_U128, 256) == 0", "bit_shr(uint128,uint128)", [MASK_U128, 256], 0)

    # Precedence: a | b ^ c & (a + 1)
    a, b, c = 5, 10, 7
    want_prec = a | (b ^ (c & (a + 1)))
    tx_and_check_last("bit_precedence(5, 10, 7)", "bit_precedence(uint128,uint128,uint128)", [a, b, c], want_prec)

    # Match enum
    for m, want in [(0, 10), (1, 20), (2, 30), (9, 99)]:
        ret = cast_call_u256(addr, "match_enum(uint8)(uint128)", m)
        check(f"call match_enum({m})", ret, want)
        cast_send(addr, "match_enum(uint8)", m)
        check(f"tx match_enum({m}) state", cast_call_u256(addr, "get_mode_code()(uint128)"), want)

    # Match int
    for code, want in [(0, 100), (1, 200), (42, 420), (77, 999)]:
        tx_and_check_last(f"match_int({code})", "match_int(uint128)", [code], want)

    # Match bool
    cast_send(addr, "match_bool(bool)", "true")
    check("match_bool(true) flag", cast_call_u256(addr, "get_flag()(bool)"), 1)
    check("match_bool(true) last", cast_call_u256(addr, "get_last()(uint128)"), 1)
    cast_send(addr, "match_bool(bool)", "false")
    check("match_bool(false) flag", cast_call_u256(addr, "get_flag()(bool)"), 0)
    check("match_bool(false) last", cast_call_u256(addr, "get_last()(uint128)"), 0)

    # Match fallthrough (no early return)
    for code, want in [(1, 11), (2, 22), (99, 33)]:
        tx_and_check_last(f"match_fallthrough({code})", "match_fallthrough(uint128)", [code], want)

    # Match without wildcard
    for code, want in [(1, 111), (2, 222), (99, 5)]:
        tx_and_check_last(f"match_no_wildcard({code})", "match_no_wildcard(uint128)", [code], want)

    return passed, failed


def main():
    with tempfile.TemporaryDirectory() as td:
        out_dir = Path(td)
        subprocess.run(
            ["cargo", "run", "-q", "-p", "zorkc", "--", "build", str(CONTRACT), "--target", "evm", "-o", str(out_dir)],
            cwd=ROOT,
            check=True,
        )
        bin_hex = (out_dir / "bitwiseandmatch.bin").read_text().strip()
        yul_path = out_dir / "bitwiseandmatch.yul"

        variants = [("native_asm", bin_hex)]
        solc = shutil.which("solc")
        if solc:
            r = subprocess.run(
                [solc, "--strict-assembly", "--optimize", "--bin", str(yul_path)],
                capture_output=True,
                text=True,
            )
            if r.returncode == 0:
                lines = [ln.strip() for ln in r.stdout.splitlines() if ln.strip()]
                if "Binary representation:" in lines:
                    idx = lines.index("Binary representation:")
                    if idx + 1 < len(lines):
                        variants.append(("solc_yul", lines[idx + 1]))

        anvil = subprocess.Popen(
            ["anvil", "--port", str(RPC_PORT), "--silent"],
            stdout=subprocess.DEVNULL,
            stderr=subprocess.DEVNULL,
        )
        try:
            wait_for_rpc()
            total_p = total_f = 0
            for label, code in variants:
                print(f"\n=== Anvil EVM: {label} ===")
                addr = deploy_bin(code)
                p, f = run_suite(label, addr)
                total_p += p
                total_f += f
            print(f"\nTOTAL ANVIL: {total_p}/{total_p + total_f} passed ({total_f} failed)")
            sys.exit(0 if total_f == 0 else 1)
        finally:
            anvil.terminate()
            anvil.wait(timeout=5)


if __name__ == "__main__":
    main()
