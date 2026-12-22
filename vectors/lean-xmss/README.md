# Vectors of ethereum/lean-xmss

`3b90ffe.json` holds the six valid vectors of `evm/test/LeanXmss.t.sol` of ethereum/lean-xmss at `3b90ffe` (the spec
pin of leanVM bindings-v0.26.0: public key `P ‖ root`, big-endian leaf index, context `leanXMSS:160-v1` ‖ `0^3`), at
leaf indices `0`, `0x2a5`, `0xffffffff`, `0xfffffd59` (twice) and `0x04030201`, copied verbatim. A test of
`src/wots.rs` verifies them with `wots::verify` (leanVM's `lean_xmss::verify`) and checks that their variants fail.
