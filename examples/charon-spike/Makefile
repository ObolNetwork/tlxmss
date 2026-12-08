# The spike links the static library of this repository's tlxmss crate: tlxmss.go points cgo at ../../include and
# ../../target/release, so the Rust build below is always the one it links.
TLXMSS_DIR := $(abspath ../..)

.PHONY: rust test latency vet keys

rust:
	cd $(TLXMSS_DIR) && nice -n 19 cargo build -j 4 --release

test: rust
	nice -n 19 go test -tags pqspike -count=1 -v -run 'TestHappyPath|TestSameSignatureForEveryQuorum|TestSharesOnlyOnCommit|TestRefuseOtherRoot|TestCrashedNode|TestByzantine' .

latency: rust
	nice -n 19 go test -tags pqspike -count=1 -v -run TestLatency .

vet: rust
	go vet -tags pqspike .

# Regenerates testdata/ (2-of-3 keystores, cache, public key) and testdata/3of4/ with fresh DKGs.
keys:
	TLXMSS_DIR=$(TLXMSS_DIR) ./genkeys.sh 2 3
	TLXMSS_DIR=$(TLXMSS_DIR) ./genkeys.sh 3 4
