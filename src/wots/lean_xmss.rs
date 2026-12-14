//! This module holds verbatim copies of the leanXMSS items of leanVM [`lean_xmss`] that the code needs and that are not
//! public at the pinned revision. Each item keeps its upstream name, and a comment names its source file.
//!
//! These copies are a deviation from the rule to never duplicate leanVM code. They hold only the items that no public
//! leanVM item replaces.
//!
//! [`lean_xmss`]: https://github.com/leanEthereum/leanVM/tree/549c90a78fec7eb4a74efc0d5b986fc7f69eac06/crates/lean_xmss

use keccak256::OUT_LEN;
use lean_xmss::Randomizer;
use lean_xmss::internals::*;
use tracing::instrument;

// Copied from `lib.rs`.
/// Randomizers tried per signature.
pub(crate) const MAX_RANDOMIZER_TRIALS: u64 = 1 << 32;

// Copied from `wots.rs`.
/// Trials hashed at once.
const GRIND_BATCH: usize = 64;

// Copied from `wots.rs`.
/// The randomizer `base + c`, both big endian, modulo `2^(8 RANDOMIZER_LEN)`: a 16-bit word, then a 128-bit one.
pub(crate) fn randomizer_plus(base: &Randomizer, c: u64) -> Randomizer {
    let (high, low) = base.split_first_chunk::<2>().unwrap();
    let (low, carry) = u128::from_be_bytes(*low.as_array().unwrap()).overflowing_add(c.into());
    let high = u16::from_be_bytes(*high).wrapping_add(carry.into());
    let mut out = [0; RANDOMIZER_LEN];
    out[..2].copy_from_slice(&high.to_be_bytes());
    out[2..].copy_from_slice(&low.to_be_bytes());
    out
}
const _: () = assert!(RANDOMIZER_LEN == 16 + 2);

// Copied from `wots.rs`.
/// The least `c` below `MAX_RANDOMIZER_TRIALS` whose randomizer `base + c`, as the first [`RANDOMIZER_LEN`] bytes of
/// `input`, makes its digest a codeword, and that codeword: the least, so signing one message again at a leaf index
/// gives the same signature. A trial costs one permutation, the input being one block.
#[instrument(name = "grind", skip_all)]
pub(crate) fn least_trial(input: &[u8; DIGEST_INPUT_LEN], base: &Randomizer) -> Option<(u64, [u8; V])> {
    let (mut inputs, mut digests) = ([*input; GRIND_BATCH], [[0; OUT_LEN]; GRIND_BATCH]);
    (0..MAX_RANDOMIZER_TRIALS).step_by(GRIND_BATCH).find_map(|first| {
        let n = (MAX_RANDOMIZER_TRIALS - first).min(GRIND_BATCH as u64) as usize;
        for (c, input) in (first..).zip(&mut inputs[..n]) {
            input[..RANDOMIZER_LEN].copy_from_slice(&randomizer_plus(base, c));
        }
        let (inputs, digests) = (&inputs[..n], &mut digests[..n]);
        keccak256::hash_many(inputs.as_flattened(), DIGEST_INPUT_LEN, digests.as_flattened_mut());
        (first..).zip(digests.iter()).find_map(|(c, d)| Some((c, codeword(d)?)))
    })
}
