#!/usr/bin/env python3
"""Pre-registration demo: a dealerless 2-of-3 DKG, then the cluster signs a DV's one-off messages.

Leaf layout (the one-offs of gasper-v0, src/layout.rs):
  leaf 0          EIP-8483 proof of possession (consensus-specs PR #5941), fixed; also emits the calldata
  leaf 1          the validator preregistration (EIP-8205), fixed, signed once
  leaf 2          the pre-signed voluntary exit, fixed, one canonical message
  leaves 3..      spare one-offs, for an explicit re-bind of the preregistration only

leanXMSS signs 40 bytes: each 32-byte signing root is padded with 8 zero bytes, as compute_signing_root of the pq
branch does (pq-orbit eda0e51e).

Every signature is checked with the CLI's `verify` (upstream leanVM `lean_xmss::verify`) and, if importable, with
py-lean-pq's `xmss_verify`.

The signing roots follow the `pq` branch where it defines them. Two are PROVISIONAL because the spec does not define
them yet: the proof-of-possession message (a TODO in pq/fork.md) and the exit message (the exit system contract's EIP
is still "EIPXXXX"). Both are built the same way as the others, under DEMO domains.

Usage: demo/prereg.py [--bin target/release/tlxmss] [--leaves 16] [--dir DIR]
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

# Domains. DOMAIN_PREREGISTRATION is from specs/_features/eip8205/beacon-chain.md; DOMAIN_VOLUNTARY_EXIT from phase0.
DOMAIN_PREREGISTRATION = bytes.fromhex("11000000")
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


def preregistration_root(pubkey: bytes, withdrawal_credentials: bytes, vrf_root: bytes) -> bytes:
    """ValidatorPreregistrationRequest {pubkey, withdrawal_credentials, vrf_root}, signed as in EIP-8205's
    is_valid_preregistration_signature (genesis domain), with the pq branch's vrf_root added."""
    obj = merkleize([bytes_root(pubkey), withdrawal_credentials, bytes_root(vrf_root)])
    return compute_signing_root(obj, compute_domain(DOMAIN_PREREGISTRATION, GENESIS_FORK_VERSION, GENESIS_VALIDATORS_ROOT))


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
    """EIP-8483's proof of possession (sys-asm#62, 31048c87, src/common/pq_pop.eas): the message is
    m0 = keccak256(POP_DOMAIN ++ chain_id as 32 B big-endian ++ BLS pubkey ++ XMSS pubkey) and m1 = 8 zero bytes, with
    POP_DOMAIN = keccak256("leanXMSS registration proof of possession v1"). The VRF root is not signed."""
    domain = keccak256(b"leanXMSS registration proof of possession v1")
    return keccak256(domain + chain_id.to_bytes(32, "big") + bls_pubkey + xmss_pubkey)


def tlxmss_binary(path: str) -> str:
    """The resolved path of the tlxmss CLI: an existing executable file named `tlxmss`, so that the demo never runs
    another program or passes a flag-like path as its first argument."""
    resolved = os.path.realpath(path)
    if os.path.basename(resolved) != "tlxmss" or not os.path.isfile(resolved) or not os.access(resolved, os.X_OK):
        sys.exit(f"--bin must be the tlxmss executable, not {path!r}")
    return resolved


def run(cmd: list[str]) -> str:
    out = subprocess.run(cmd, capture_output=True, text=True)
    if out.returncode != 0:
        sys.exit(f"{' '.join(cmd)} failed:\n{out.stderr[-2000:]}")
    return out.stdout.strip().splitlines()[-1]


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("--bin", default="target/release/tlxmss")
    ap.add_argument("--leaves", type=int, default=16, help="a power of two, the key's prefix of leaves")
    ap.add_argument("--bls-pubkey", default="0x" + "aa" * 48, help="the DV's BLS validator pubkey, for EIP-8483")
    ap.add_argument("--chain-id", type=int, default=0x7A69, help="the chain the registration is for")
    ap.add_argument("--vrf-slots", type=int, default=1 << 16, help="the VRF tree covers slots 0..N")
    ap.add_argument("--dir", default=None, help="key dirs and logs (default: a temp dir)")
    ap.add_argument("--port", type=int, default=47560)
    a = ap.parse_args()
    assert a.leaves & (a.leaves - 1) == 0 and a.leaves >= 4
    a.bin = tlxmss_binary(a.bin)
    if not re.fullmatch(r"(0x)?[0-9a-fA-F]{96}", a.bls_pubkey):
        sys.exit("--bls-pubkey must be 48 bytes of hex")
    if not 0 < a.port < 65536 - 100:
        sys.exit("--port out of range")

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

        withdrawal_credentials = bytes.fromhex("02" + "00" * 11) + bytes.fromhex("ab" * 20)  # demo 0x02 address
        bls_pubkey = bytes.fromhex(a.bls_pubkey.removeprefix("0x"))
        assert len(bls_pubkey) == 48, "--bls-pubkey is 48 bytes"
        plan = [(0, "EIP-8483 proof of possession", pop_root(pk, bls_pubkey, a.chain_id)),
                (1, "preregistration", preregistration_root(pk, withdrawal_credentials, vrf_root))]
        plan += [(2, "exit (provisional)", exit_root(pk))]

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
            ok &= cli and py is not False and len(sig) == 2264
            if leaf == 0:
                # EIP-8483 registration calldata for the validator contract: BLS pubkey ++ pq_data ++ proof (48 + 40 + 40 +
                # 2,264 = 2,392 B). The signature goes in as leanVM produces it, with its little-endian leaf index
                # inside: ethereum/lean-xmss#50 and sys-asm#62 at bc5fa024 read it that way.
                calldata = bls_pubkey + pk + vrf_root + sig
                open(f"{d}/eip8483-registration.calldata", "w").write(calldata.hex())
            print(f"leaf {leaf:>3} {what:<34} {len(sig)} B in {ms:5.0f} ms  leanVM verify={cli}  py-lean-pq={py}")

        # A used leaf must refuse another message.
        clash = subprocess.run([a.bin, "sign", "--admin", admin, "--leaf", "1", "--msg", "ff" * 40], capture_output=True, text=True)
        refused = clash.returncode != 0 or "another message" in (clash.stdout + clash.stderr)
        print(f"second message at leaf 1 refused: {refused}")
        ok &= refused
        print(f"EIP-8483 registration calldata ({len(calldata)} B, chain {a.chain_id}): {d}/eip8483-registration.calldata")
        print("PASS" if ok else "FAIL")
        sys.exit(0 if ok else 1)
    finally:
        for p in procs:
            p.send_signal(signal.SIGTERM)
        for p in procs:
            p.wait(timeout=10)


if __name__ == "__main__":
    main()
