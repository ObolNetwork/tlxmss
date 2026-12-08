#!/usr/bin/env bash
# Generates the t-of-n threshold leanXMSS keys of the spike with the tlxmss CLI: n operators run a DKG of 16 leaves
# (and 16 VRF slots), then each exports a keystore (PBKDF2, password "pqspike") and the public SSZ cache, which is the
# same for all operators.
#
# Usage: ./genkeys.sh [t n]   (uses this repository's target/release/tlxmss)
#   2 3 (default) writes testdata/ (the 2-of-3 keys at the top level); any other shape writes testdata/<t>of<n>/.
set -euo pipefail

here="$(cd "$(dirname "$0")" && pwd)"
tlxmss_dir="$(cd "$(dirname "$0")/../.." && pwd)"
t="${1:-2}"
n="${2:-3}"
(cd "$tlxmss_dir" && nice -n 19 cargo build -j 4 --release --quiet)
bin="$tlxmss_dir/target/release/tlxmss"

if [ "$t" = 2 ] && [ "$n" = 3 ]; then
	out="$here/testdata"
else
	out="$here/testdata/${t}of${n}"
fi

work="$(mktemp -d)"
pids=()
cleanup() {
	for pid in "${pids[@]}"; do kill "$pid" 2>/dev/null || true; done
	rm -rf "$work"
}
trap cleanup EXIT

ports=()
for i in $(seq 0 $((n - 1))); do ports+=($((47460 + i))); done

for i in $(seq 0 $((n - 1))); do
	peers=()
	for j in $(seq 0 $((n - 1))); do
		[ "$i" = "$j" ] || peers+=(--peers "127.0.0.1:${ports[$j]}")
	done
	admin=()
	[ "$i" = 0 ] && admin=(--admin 127.0.0.1:48460)
	"$bin" serve --addr "127.0.0.1:${ports[$i]}" "${peers[@]}" --sk "$work/p$i" --threshold "$t" "${admin[@]}" \
		2>"$work/serve$i.log" &
	pids+=($!)
done

for _ in $(seq 50); do
	grep -q "ready" "$work/serve0.log" 2>/dev/null && break
	sleep 0.2
done

"$bin" dkg --admin 127.0.0.1:48460 --leaves 16 --vrf-slots 16 --threshold "$t" >"$work/pk" 2>"$work/dkg.log"
echo "$t-of-$n public key $(cat "$work/pk")"

# Only the keystore files of this shape are replaced: testdata/ also holds the subdirectories of other shapes.
mkdir -p "$out"
rm -f "$out"/keystore-*.json "$out/cache.ssz" "$out/pubkey.hex"
for i in $(seq 0 $((n - 1))); do
	TLXMSS_PASSWORD=pqspike "$bin" export --sk "$work/p$i" --out "$out/keystore-$i.json" \
		--cache "$work/cache-$i.ssz" --kdf pbkdf2 >/dev/null 2>&1
done
for i in $(seq 1 $((n - 1))); do
	cmp "$work/cache-0.ssz" "$work/cache-$i.ssz"
done
cp "$work/cache-0.ssz" "$out/cache.ssz"
cp "$work/pk" "$out/pubkey.hex"
ls -l "$out"
