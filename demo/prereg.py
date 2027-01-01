#!/usr/bin/env python3
"""Pre-registration demo: a dealerless 2-of-3 DKG, then the cluster signs a DV's one-off messages.

Leaf layout (the one-offs of gasper-v0, src/layout.rs):
  leaf 0          EIP-8483 proof of possession, fixed; emits the registration calldata of the merged
                  ethereum/sys-asm#62 (f5e68060) and the call of the standalone leanXMSS verifier
  leaf 1          the deposit proof of possession of EIP-8394 as ethereum/EIPs#12968 revises it (1917feab, an open
                  draft), fixed, signed once; emits the deposit, preregister and finalize calldata
  leaf 2          the pre-signed voluntary exit, fixed, one canonical message
  leaves 3..      spare one-offs, for an explicit re-bind of the deposit proof only

The key is leanXMSS at leanVM bindings-v0.26.0, the format of ethereum/lean-xmss 627950c / 3b90ffe: the public key is
P || root, the signature's leaf index is big-endian, and the signed context is "leanXMSS:160-v1" and 3 zero bytes.

leanXMSS signs 40 bytes: each 32-byte signing root is padded with 8 zero bytes, as compute_signing_root of the pq
branch does (pq-orbit eda0e51e).

Every signature is checked with the CLI's `verify` (upstream leanVM `lean_xmss::verify`), with py-lean-pq's
`xmss_verify` if it is importable, and with `verify` of ethereum/lean-xmss's evm/xmss.py if --lean-xmss names a
checkout.

The exit message is PROVISIONAL: the exit system contract's EIP is still "EIPXXXX", so it is built under the phase0
exit domain at the genesis fork version. The deposit proof is provisional with EIPs#12968: it binds the chain and the
configuration, not a contract, so a proof signed here is valid on any contract of that draft on that chain. Use
throwaway keys and a devnet chain id.

Usage: demo/prereg.py [--leaves 16] [--dir DIR] [--lean-xmss PATH]
       demo/prereg.py --deposit-vector   (prints the deposit proof message of fixed inputs, a vector for src/deposit.rs)
"""

import argparse
import re
import hashlib
import os
import shutil
import signal
import subprocess
import sys
import tempfile
import time

# DOMAIN_VOLUNTARY_EXIT is phase0's.
DOMAIN_VOLUNTARY_EXIT = bytes.fromhex("04000000")
GENESIS_FORK_VERSION = bytes.fromhex("00000000")
GENESIS_VALIDATORS_ROOT = bytes(32)  # a devnet would use its own


def sha256(b: bytes) -> bytes:
    return hashlib.sha256(b).digest()


def merkleize(chunks: list[bytes]) -> bytes:
    """SSZ merkleization of 32-byte chunks, padded to a power of two."""
    assert all(len(c) == 32 for c in chunks)
    n = 1
    while n < len(chunks):
        n *= 2
    layer = chunks + [bytes(32)] * (n - len(chunks))
    while len(layer) > 1:
        layer = [sha256(layer[i] + layer[i + 1]) for i in range(0, len(layer), 2)]
    return layer[0]


def bytes_root(b: bytes) -> bytes:
    """hash_tree_root of a ByteVector: its 32-byte chunks, the last padded with zeros, merkleized (Bytes40: two)."""
    return merkleize([b[i:i + 32].ljust(32, b"\0") for i in range(0, len(b), 32)])


def compute_domain(domain_type: bytes, fork_version: bytes, genesis_validators_root: bytes) -> bytes:
    fork_data_root = merkleize([fork_version.ljust(32, b"\0"), genesis_validators_root])
    return domain_type + fork_data_root[:28]


def compute_signing_root(object_root: bytes, domain: bytes) -> bytes:
    return merkleize([object_root, domain])


def exit_root(pubkey: bytes) -> bytes:
    """PROVISIONAL. VoluntaryExitRequest {pubkey} under a genesis-version domain, so a pre-signed exit never expires
    (as EIP-7044 did for BLS exits)."""
    obj = merkleize([bytes_root(pubkey)])
    return compute_signing_root(obj, compute_domain(DOMAIN_VOLUNTARY_EXIT, GENESIS_FORK_VERSION, GENESIS_VALIDATORS_ROOT))


def keccak256(b: bytes) -> bytes:
    try:
        from Crypto.Hash import keccak  # pycryptodome
    except ImportError:
        sys.exit("the EIP-8483 proof of possession needs Keccak-256: pip install pycryptodome")
    return keccak.new(digest_bits=256, data=b).digest()


def pop_root(xmss_pubkey: bytes, bls_pubkey: bytes, chain_id: int) -> bytes:
    """EIP-8483's proof of possession (sys-asm#62, merged at f5e68060, src/common/pq_pop.eas): the message is
    m0 = keccak256(POP_DOMAIN ++ chain_id as 32 B big-endian ++ BLS pubkey ++ XMSS pubkey (P ++ root)) and m1 = 8 zero
    bytes, with POP_DOMAIN = keccak256("leanXMSS registration proof of possession v1"). The VRF root is not signed."""
    domain = keccak256(b"leanXMSS registration proof of possession v1")
    return keccak256(domain + chain_id.to_bytes(32, "big") + bls_pubkey + xmss_pubkey)


def registration_calldata(bls_pubkey: bytes, xmss_pubkey: bytes, vrf_root: bytes, sweep_threshold: int,
                          sig: bytes) -> bytes:
    """EIP-8483's 2,394-byte registration (sys-asm#62 f5e68060, pq_validator_registrations): BLS pubkey (48) ++ pq_data
    (XMSS pubkey (40) ++ VRF root (40)) ++ sweep threshold (2, little-endian, whole ETH) ++ the signature (2,264). The
    contract sends it with the 0.0005 ETH fee from the withdrawal address."""
    out = bls_pubkey + xmss_pubkey + vrf_root + sweep_threshold.to_bytes(2, "little") + sig
    assert len(out) == 2394
    return out


def verifier_calldata(xmss_pubkey: bytes, msg: bytes, sig: bytes) -> bytes:
    """The canonical 2,596-byte call verify(bytes pk, bytes message, bytes sig) (selector 0xde8f50a1) of the standalone
    leanXMSS verifier of ethereum/lean-xmss, which sys-asm#62 STATICCALLs."""
    def tail(b: bytes) -> bytes:
        return len(b).to_bytes(32, "big") + b + bytes(-len(b) % 32)
    pk, m, s = tail(xmss_pubkey), tail(msg), tail(sig)
    offsets = [96, 96 + len(pk), 96 + len(pk) + len(m)]
    out = bytes.fromhex("de8f50a1") + b"".join(o.to_bytes(32, "big") for o in offsets) + pk + m + s
    assert len(out) == 2596
    return out


# EIP-8394 as ethereum/EIPs#12968 (1917feab) revises it: one-byte calldata tags, no fee.
VALIDATOR_PROOF_DOMAIN_TAG = b"PQ validator deposit v1"
TAG_DEPOSIT, TAG_PREREGISTER, TAG_FINALIZE = b"\x07", b"\x0b", b"\x0c"


def validator_configuration(xmss_pubkey: bytes, vrf_root: bytes, execution_address: bytes,
                            max_effective_balance_gwei: int) -> bytes:
    """The SSZ ValidatorDepositRequest without its final amount: pubkey (40) ++ vrf_root (40) ++ execution_address (20)
    ++ max_effective_balance (8, little-endian gwei), 108 bytes."""
    out = xmss_pubkey + vrf_root + execution_address + max_effective_balance_gwei.to_bytes(8, "little")
    assert len(out) == 108
    return out


def deposit_root(configuration: bytes, chain_id: int) -> bytes:
    """The deposit proof's digest, keccak256(VALIDATOR_PROOF_DOMAIN ++ uint256_be(chain_id) ++ configuration), with
    VALIDATOR_PROOF_DOMAIN = keccak256("PQ validator deposit v1"). The amount is not signed."""
    return keccak256(keccak256(VALIDATOR_PROOF_DOMAIN_TAG) + chain_id.to_bytes(32, "big") + configuration)


# The inputs of the deposit vector of src/deposit.rs.
VECTOR_CHAIN_ID = 1
VECTOR_PUBKEY = bytes(range(1, 41))
VECTOR_VRF_ROOT = bytes(range(41, 81))
VECTOR_EXECUTION_ADDRESS = bytes.fromhex("8394" * 10)
VECTOR_MAX_EFFECTIVE_BALANCE_GWEI = 2048 * 10**9


def deposit_vector() -> None:
    configuration = validator_configuration(VECTOR_PUBKEY, VECTOR_VRF_ROOT, VECTOR_EXECUTION_ADDRESS,
                                            VECTOR_MAX_EFFECTIVE_BALANCE_GWEI)
    print(f"configuration {configuration.hex()}")
    print(f"message       {(deposit_root(configuration, VECTOR_CHAIN_ID) + bytes(8)).hex()}")


def tlxmss_binary() -> str:
    """The tlxmss CLI of this checkout, `target/release/tlxmss` (build it with `cargo build --release`). It is never
    taken from the command line, so the demo runs nothing else."""
    path = os.path.join(os.path.dirname(os.path.dirname(os.path.realpath(__file__))), "target", "release", "tlxmss")
    if not (os.path.isfile(path) and os.access(path, os.X_OK)):
        sys.exit(f"build the CLI first: cargo build --release ({path} is missing)")
    return path


def run(cmd: list[str]) -> str:
    out = subprocess.run(cmd, capture_output=True, text=True)
    if out.returncode != 0:
        sys.exit(f"{' '.join(cmd)} failed:\n{out.stderr[-2000:]}")
    return out.stdout.strip().splitlines()[-1]


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("--leaves", type=int, default=16, help="a power of two, the key's prefix of leaves")
    ap.add_argument("--bls-pubkey", default="0x" + "aa" * 48, help="the DV's BLS validator pubkey, for EIP-8483")
    ap.add_argument("--chain-id", type=int, default=0x7A69, help="the chain the registration is for")
    ap.add_argument("--vrf-slots", type=int, default=1 << 16, help="the VRF tree covers slots 0..N")
    ap.add_argument("--sweep-threshold", type=int, default=0, help="whole ETH, 0 for none, else 32 to 2048")
    ap.add_argument("--amount-gwei", type=int, default=32 * 10**9, help="the deposit amount, unsigned")
    ap.add_argument("--max-effective-balance-gwei", type=int, default=2048 * 10**9, help="signed in the deposit proof")
    ap.add_argument("--deposit-vector", action="store_true", help="print the deposit vector of src/deposit.rs and exit")
    ap.add_argument("--lean-xmss", default=None, help="an ethereum/lean-xmss checkout: also verify with its evm/xmss.py")
    ap.add_argument("--dir", default=None, help="key dirs and logs (default: a temp dir)")
    ap.add_argument("--port", type=int, default=47560)
    a = ap.parse_args()
    if a.deposit_vector:
        deposit_vector()
        return
    assert a.leaves & (a.leaves - 1) == 0 and a.leaves >= 4
    a.bin = tlxmss_binary()
    if not re.fullmatch(r"(0x)?[0-9a-fA-F]{96}", a.bls_pubkey):
        sys.exit("--bls-pubkey must be 48 bytes of hex")
    if not 0 < a.port < 65536 - 100:
        sys.exit("--port out of range")
    if a.sweep_threshold and not 32 <= a.sweep_threshold <= 2048:
        sys.exit("--sweep-threshold is 0 or 32 to 2048")

    reference = None
    if a.lean_xmss:
        import importlib.util
        spec = importlib.util.spec_from_file_location("lean_xmss_reference", os.path.join(a.lean_xmss, "evm", "xmss.py"))
        reference = importlib.util.module_from_spec(spec)
        spec.loader.exec_module(reference)

    try:
        import py_lean_pq
    except ImportError:
        py_lean_pq = None
        print("py-lean-pq not importable: checking with the CLI verifier only")

    d = a.dir or tempfile.mkdtemp(prefix="thlx-demo-")
    shutil.rmtree(d, ignore_errors=True)
    os.makedirs(d)
    ports = [a.port + i for i in range(3)]
    admin = f"127.0.0.1:{a.port + 100}"
    procs = []
    try:
        for i, p in enumerate(ports):
            cmd = [a.bin, "serve", "--addr", f"127.0.0.1:{p}", "--sk", f"{d}/p{i}"]
            cmd += [x for j, q in enumerate(ports) if j != i for x in ("--peers", f"127.0.0.1:{q}")]
            if i == 0:
                cmd += ["--admin", admin]
            procs.append(subprocess.Popen(cmd, stdout=subprocess.DEVNULL, stderr=open(f"{d}/p{i}.log", "w")))
        time.sleep(2)

        t0 = time.time()
        out = subprocess.run([a.bin, "dkg", "--admin", admin, "--leaves", str(a.leaves), "--vrf-slots", str(a.vrf_slots)],
                             capture_output=True, text=True)
        if out.returncode != 0:
            sys.exit(f"dkg failed:\n{out.stderr[-2000:]}")
        pk = bytes.fromhex(out.stdout.strip().splitlines()[-1])
        vrf_root = bytes.fromhex(next(l.split()[1] for l in out.stderr.splitlines() if l.startswith("vrf_root ")))
        print(f"DKG 2-of-3, {a.leaves} leaves, VRF over {a.vrf_slots} slots: {time.time() - t0:.1f} s")
        print(f"  pubkey   {pk.hex()}\n  vrf_root {vrf_root.hex()}")

        # Every operator holds the same VRF seed; check it, and the root and a proof, with py-lean-pq.
        seeds = {open(f"{d}/p{i}/prawns/vrf_seed", "rb").read() for i in range(3)}
        vrf_ok = len(seeds) == 1
        if py_lean_pq:
            key = py_lean_pq.VrfKey.from_seed_pruned(seeds.pop(), 0, a.vrf_slots)
            vrf_ok &= key.root() == vrf_root
            try:
                py_lean_pq.vrf_verify(vrf_root, 7, key.proof(7))
            except Exception:
                vrf_ok = False
        print(f"  one VRF seed at all operators, root and slot-7 proof check with py-lean-pq: {vrf_ok}")

        execution_address = bytes.fromhex("ab" * 20)  # a demo withdrawal address
        bls_pubkey = bytes.fromhex(a.bls_pubkey.removeprefix("0x"))
        assert len(bls_pubkey) == 48, "--bls-pubkey is 48 bytes"
        configuration = validator_configuration(pk, vrf_root, execution_address, a.max_effective_balance_gwei)
        plan = [(0, "EIP-8483 proof of possession", pop_root(pk, bls_pubkey, a.chain_id)),
                (1, "EIP-8394 deposit proof", deposit_root(configuration, a.chain_id))]
        plan += [(2, "exit (provisional)", exit_root(pk))]
        files = []

        ok = vrf_ok
        for leaf, what, root in plan:
            msg = root + bytes(8)
            t0 = time.time()
            sig = bytes.fromhex(run([a.bin, "sign", "--admin", admin, "--leaf", str(leaf), "--msg", msg.hex()]))
            ms = (time.time() - t0) * 1000
            cli = run([a.bin, "verify", "--pk", pk.hex(), "--msg", msg.hex(), "--sig", sig.hex()]) == "true"
            py = None
            if py_lean_pq:
                try:
                    py_lean_pq.xmss_verify(pk, msg, sig)
                    py = True
                except Exception:
                    py = False
            ref = None
            if reference:
                ref = bool(reference.verify(pk, msg, sig))
            # The leaf index is the signature's first 4 bytes, big-endian.
            ok &= cli and py is not False and ref is not False and len(sig) == 2264
            ok &= int.from_bytes(sig[:4], "big") == leaf
            if leaf == 0:
                calldata = registration_calldata(bls_pubkey, pk, vrf_root, a.sweep_threshold, sig)
                files.append(("eip8483-registration.calldata", calldata))
                files.append(("lean-xmss-verify.calldata", verifier_calldata(pk, msg, sig)))
            if leaf == 1:
                record = configuration + a.amount_gwei.to_bytes(8, "little")
                assert len(record + sig) == 2380 and len(configuration + sig) == 2372
                files.append(("eip8394-deposit.calldata", TAG_DEPOSIT + record + sig))
                files.append(("eip8394-preregister.calldata", TAG_PREREGISTER + configuration + sig))
                files.append(("eip8394-finalize.calldata", TAG_FINALIZE + record))
            print(f"leaf {leaf:>3} {what:<34} {len(sig)} B in {ms:5.0f} ms  leanVM verify={cli}  py-lean-pq={py}  "
                  f"lean-xmss xmss.py={ref}")

        # A used leaf must refuse another message.
        clash = subprocess.run([a.bin, "sign", "--admin", admin, "--leaf", "1", "--msg", "ff" * 40], capture_output=True, text=True)
        refused = clash.returncode != 0 or "another message" in (clash.stdout + clash.stderr)
        print(f"second message at leaf 1 refused: {refused}")
        ok &= refused
        for name, data in files:
            open(f"{d}/{name}", "w").write(data.hex())
            print(f"{name:<32} {len(data):>5} B (chain {a.chain_id}): {d}/{name}")
        print("PASS" if ok else "FAIL")
        sys.exit(0 if ok else 1)
    finally:
        for p in procs:
            p.send_signal(signal.SIGTERM)
        for p in procs:
            p.wait(timeout=10)


if __name__ == "__main__":
    main()
