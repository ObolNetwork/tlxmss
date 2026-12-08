// Copyright © 2026 Obol Labs Inc. SPDX-License-Identifier: MIT OR Apache-2.0

// Package pqspike is a spike of post-quantum distributed-validator signing with one validator-client call per duty:
// charon's QBFT decides (duty data, leaf), each node's PRAWNS round-1 share rides on its QBFT COMMIT, and after the
// decision one round-2 exchange produces a standard 1,556-byte leanXMSS signature.
//
// The code is behind the build tag pqspike, since it links the Rust static library of the tlxmss crate through cgo:
//
//	make -C examples/charon-spike test
//
// It is its own Go module, pinned to a charon commit, and imports charon's core/qbft. See README.md.
package pqspike
