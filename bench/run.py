#!/usr/bin/env python3
"""Benchmark the tlxmss DKG and signing on localhost, optionally over an emulated link.

For each (threshold, leaves, upload Mbps, RTT ms) it starts n operators (n = 2t-1 unless --n gives one count for each
--t, as --t 3 --n 4 for 3-of-4), runs one DKG of a `leaves` prefix,
signs a few messages at spread-out leaves, verifies them with leanVM's verifier, and appends one CSV row.

The link is emulated in the transport (TLXMSS_UPLOAD_MBPS, TLXMSS_RTT_MS): every operator gets the same upload cap,
shared by its peers, and a one-way delay of half the RTT. All operators share this host's CPUs, so compute-bound rows
are slower than on one machine per operator.

Usage:
  bench/run.py --t 2 --leaves 1024 4096 --mbps 0 100 500 --rtt 0 140 --out bench/results.csv
  bench/run.py --t 3 --n 4 --leaves 1024 4096 --out bench/results-bft.csv
  (0 = no emulation for that knob)
"""

import argparse
import csv
import hashlib
import itertools
import os
import re
import signal
import subprocess
import sys
import tempfile
import time

LINE = re.compile(
    r"tree: (\d+) keys in ([\d.]+)(ms|s|µs) .*? (\d+) batches of \d+ chains in (\d+) rounds, (\d+) batches of \d+ keys "
    r"in (\d+) rounds, (\d+) ANDs, (\d+) bytes sent, (\d+) bytes of peak RSS"
)
FIELDS = ["t", "n", "leaves", "concurrency", "batch_size", "upload_mbps", "rtt_ms", "dkg_wall_s", "ceremony_s", "sent_bytes_max", "sent_bytes_per_leaf",
          "chain_rounds", "key_rounds", "ands", "peak_rss_bytes_max", "sign_ms_median", "signatures_verified", "host_cpus",
          "commit", "started", "sent_bytes_min", "sent_bytes_mean", "peak_rss_bytes_min"]


def seconds(value: str, unit: str) -> float:
    return float(value) * {"s": 1, "ms": 1e-3, "µs": 1e-6}[unit]


def run(cmd, timeout=None):
    out = subprocess.run(cmd, capture_output=True, text=True, timeout=timeout)
    if out.returncode != 0:
        raise RuntimeError(f"{' '.join(cmd)}: {out.stderr[-1500:]}")
    return out.stdout.strip().splitlines()[-1]


def one(binary, t, n, leaves, mbps, rtt, port, workdir, signs, concurrency, batch):
    d = tempfile.mkdtemp(prefix=f"t{t}n{n}-l{leaves}-u{mbps}-r{rtt}-", dir=workdir)
    env = dict(os.environ)
    env.pop("TLXMSS_UPLOAD_MBPS", None)
    env.pop("TLXMSS_RTT_MS", None)
    if mbps:
        env["TLXMSS_UPLOAD_MBPS"] = str(mbps)
    if rtt:
        env["TLXMSS_RTT_MS"] = str(rtt)
    ports = [port + i for i in range(n)]
    admin = f"127.0.0.1:{port + 100}"
    procs = []
    try:
        for i, p in enumerate(ports):
            cmd = [binary, "serve", "--addr", f"127.0.0.1:{p}", "--sk", f"{d}/p{i}",
                   "--concurrency", str(concurrency), "--batch-size", str(batch)]
            cmd += [x for j, q in enumerate(ports) if j != i for x in ("--peers", f"127.0.0.1:{q}")]
            if n != 2 * t - 1:
                cmd += ["--threshold", str(t)]
            if i == 0:
                cmd += ["--admin", admin]
            procs.append(subprocess.Popen(cmd, stdout=subprocess.DEVNULL, stderr=open(f"{d}/p{i}.log", "w"), env=env))
        time.sleep(1 + n * 0.3)
        t0 = time.time()
        pk = run([binary, "dkg", "--admin", admin, "--leaves", str(leaves)])
        wall = time.time() - t0
        stats = []
        for i in range(n):
            m = [LINE.search(l) for l in open(f"{d}/p{i}.log")]
            m = [x for x in m if x]
            if not m:
                raise RuntimeError(f"no tree summary in {d}/p{i}.log")
            stats.append(m[-1])
        # Sign at spread-out leaves, each a distinct message.
        at = sorted({0, 1, leaves // 2, leaves - 1} | {leaves * k // signs for k in range(signs)})[:signs]
        times, ok = [], 0
        for leaf in at:
            msg = hashlib.sha256(f"bench {leaf}".encode()).hexdigest() + "00000000"  # a 36-byte message: a signing root and 4 zero bytes
            s0 = time.time()
            sig = run([binary, "sign", "--admin", admin, "--leaf", str(leaf), "--msg", msg])
            times.append((time.time() - s0) * 1000)
            ok += run([binary, "verify", "--pk", pk, "--msg", msg, "--sig", sig]) == "true"
        times.sort()
        g = stats[0]
        sents = [int(s.group(9)) for s in stats]
        sent = max(sents)
        return {
            "t": t, "n": n, "leaves": leaves, "concurrency": concurrency, "batch_size": batch, "upload_mbps": mbps, "rtt_ms": rtt,
            "dkg_wall_s": round(wall, 2), "ceremony_s": round(max(seconds(s.group(2), s.group(3)) for s in stats), 2),
            "sent_bytes_max": sent, "sent_bytes_per_leaf": round(sent / leaves),
            "chain_rounds": g.group(5), "key_rounds": g.group(7), "ands": g.group(8),
            "peak_rss_bytes_max": max(int(s.group(10)) for s in stats),
            "sign_ms_median": round(times[len(times) // 2], 1), "signatures_verified": f"{ok}/{len(at)}",
            "sent_bytes_min": min(sents), "sent_bytes_mean": round(sum(sents) / n),
            "peak_rss_bytes_min": min(int(s.group(10)) for s in stats),
        }
    finally:
        for p in procs:
            p.send_signal(signal.SIGTERM)
        for p in procs:
            try:
                p.wait(timeout=10)
            except subprocess.TimeoutExpired:
                p.kill()


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--bin", default="target/release/tlxmss")
    ap.add_argument("--t", type=int, nargs="+", default=[2])
    ap.add_argument("--n", type=int, nargs="+", default=None, help="the count of operators for each --t, else 2t-1")
    ap.add_argument("--leaves", type=int, nargs="+", default=[1024])
    ap.add_argument("--mbps", type=float, nargs="+", default=[0])
    ap.add_argument("--rtt", type=float, nargs="+", default=[0])
    ap.add_argument("--concurrency", type=int, nargs="+", default=[24], help="batches in flight per operator")
    ap.add_argument("--batch-size", type=int, default=128, help="chains per batch, a multiple of 4")
    ap.add_argument("--signs", type=int, default=4)
    ap.add_argument("--port", type=int, default=47700)
    ap.add_argument("--workdir", default=None)
    ap.add_argument("--out", default="bench/results.csv")
    a = ap.parse_args()
    binary = os.path.abspath(a.bin)
    commit = subprocess.run(["git", "rev-parse", "--short", "HEAD"], capture_output=True, text=True).stdout.strip()
    workdir = a.workdir or tempfile.mkdtemp(prefix="thlx-bench-")
    new = not os.path.exists(a.out)
    with open(a.out, "a", newline="") as f:
        w = csv.DictWriter(f, FIELDS)
        if new:
            w.writeheader()
        ns = a.n or [2 * t - 1 for t in a.t]
        assert len(ns) == len(a.t), "one --n for each --t"
        for (t, n), leaves, mbps, rtt, conc in itertools.product(zip(a.t, ns), a.leaves, a.mbps, a.rtt, a.concurrency):
            assert leaves & (leaves - 1) == 0, "leaves must be a power of two"
            started = time.strftime("%Y-%m-%dT%H:%M:%S")
            try:
                row = one(binary, t, n, leaves, mbps, rtt, a.port, workdir, a.signs, conc, a.batch_size)
            except Exception as e:
                print(f"t={t} n={n} leaves={leaves} mbps={mbps} rtt={rtt} concurrency={conc}: FAILED {e}", file=sys.stderr)
                continue
            row.update(host_cpus=os.cpu_count(), commit=commit, started=started)
            w.writerow(row)
            f.flush()
            print(", ".join(f"{k}={row[k]}" for k in FIELDS[:18] + FIELDS[-3:]), flush=True)


if __name__ == "__main__":
    main()
