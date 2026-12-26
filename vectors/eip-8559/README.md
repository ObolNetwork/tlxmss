# EIP-8559 interop vector

`ethstaker-leaf0.json` is the EIP-8559 file (ethereum/EIPs PR #12926 at `e279dc82`) that ethstaker-deposit-cli writes
next to a solo leanXMSS keystore after it signs the EIP-8483 proof of possession at leaf 0: `mark_leaf_used` of
`ethstaker_deposit/signing_protection.py`, branch `feat/eip-8483` at `15b6e3c`, run unmodified with

- `genesis_validators_root` `0x4b363db94e286120d76eb905340fdd4e54bfe9f06bf33ff6cf5ad27f511bfe95` (the EIP's example);
- the 40-byte public key `0x10 0x11 … 0x37`;
- leaf `0`.

`src/interchange.rs` imports it into leaf records and checks that leaf 0 is closed and leaves 1 and 2 are not.

`eip-example.json` is the "Example JSON Instance" of the EIP at `e279dc82`, verbatim. Its keys are 32 bytes, so for a
40-byte leanXMSS key it holds no item of the key: an import refuses it, and takes it once an item of the key is added.
