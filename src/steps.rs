//! This module splits the PRAWNS signing of [`crate::prawns::sign`] into stateless steps, so a client with its own
//! transport and its own agreement, such as the consensus of a DV client, drives the rounds.
//!
//! - Round 1 opens `ρ_e = F(A_rnd(e))`. Its part does not depend on the message: its masks take the tag
//!   [`MASK_ROUND1`] and a context of 32 bytes that the caller chooses, in place of the message. A caller binds the
//!   context to the agreement step that releases the part, as a consensus instance and round, so that parts of two
//!   steps do not combine.
//! - [`Signer::combine_round1`] checks the combined value against the commitment `c_e` of the key.
//! - Round 2 opens the chain values for the codeword of `(ρ_e, m)`, with the masks of [`crate::prawns::eval`] bound to
//!   `m`, as the networked signer does. So both give the same signature for the same `(e, m)`.
//! - [`Signer::round2_shares`] first records `(e, m)` durably under `acknowledgement{e}`, the record of
//!   [`crate::node::serve`], and refuses another message at a leaf that holds one. A records directory that the
//!   networked signer shares keeps one root for each leaf across both. The record of a `(leaf, root)` is written and
//!   synced once: round 2 for another quorum of the same `(leaf, root)`, as a client that tries several quorums runs
//!   it, finds it durable and does no I/O.
//! - The steps hold no state of a signing, except a cache of the randomizer searches.
//!
//! Release a round-1 part only once the message at the key is fixed, as `doc/sign.md`, 4.1, asks: with a value of
//! `ρ_e`, a quorum of parts of round 2 for any message gives a signature, and only the records keep an honest operator
//! to one message.

use std::collections::HashMap;
use std::path::{Path, PathBuf};
use std::sync::Mutex;

use crate::keystore::Keystore;
use crate::node::serve;
use crate::node::store::record;
use crate::prawns::{self, MASK, MASK_ROUND1};
use crate::signer::{KeyShare, Signature};
use crate::wots::{self, Digest, Message, V, prf_address, randomizer_address, xor};

/// The error of a step.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum StepError {
    /// A malformed argument: a quorum that is not `t` distinct operators, a share of the wrong size.
    Invalid(String),
    /// A request that this operator refuses: a leaf with no key, a quorum without this operator, or a leaf that holds
    /// another root. A retry cannot help.
    Refused(String),
    /// The shares do not give a value that matches the commitment, or a signature that verifies.
    Failed(String),
}

impl std::fmt::Display for StepError {
    fn fmt(&self, f: &mut std::fmt::Formatter) -> std::fmt::Result {
        match self {
            StepError::Invalid(reason) => write!(f, "invalid: {reason}"),
            StepError::Refused(reason) => write!(f, "refused: {reason}"),
            StepError::Failed(reason) => write!(f, "failed: {reason}"),
        }
    }
}

impl std::error::Error for StepError {}

/// The randomizer and the chain positions of a `(leaf, root)`.
type Grind = ([u8; 16], [usize; V]);

/// The searches that the cache keeps at most, a bound on its memory.
const GRINDS: usize = 1024;

/// The signing steps of one operator: its key share and its leaf records.
pub struct Signer {
    key: KeyShare,
    records: PathBuf,
    grinds: Mutex<HashMap<(u32, Message), Grind>>,
}

impl Signer {
    /// The steps of `key`, with the leaf records in `records`, which it creates if necessary.
    pub fn new(key: KeyShare, records: &Path) -> Result<Signer, String> {
        serve::create_records(records).map_err(|error| format!("{}: {error}", records.display()))?;
        Ok(Signer {
            key,
            records: records.to_path_buf(),
            grinds: Mutex::new(HashMap::new()),
        })
    }

    /// The steps of the key share of a keystore with its cache, as `export` writes them.
    pub fn open(keystore: &Path, password: &str, cache: &Path, records: &Path) -> Result<Signer, String> {
        let keystore = Keystore::read(keystore)?;
        Signer::new(KeyShare::from_keystore(&keystore, password, cache)?, records)
    }

    pub fn key(&self) -> &KeyShare {
        &self.key
    }

    /// The quorum sorted, if it is `t` distinct operators below `n`, with this operator if `member`.
    fn quorum(&self, quorum: &[usize], member: bool) -> Result<Vec<usize>, StepError> {
        let (n, t) = (self.key.operators(), self.key.threshold());
        let mut sorted = quorum.to_vec();
        sorted.sort();
        sorted.dedup();
        if sorted.len() != quorum.len() || sorted.len() != t || sorted.iter().any(|&j| j >= n) {
            return Err(StepError::Invalid(format!(
                "the quorum must be {t} distinct operators below {n}"
            )));
        }
        if member && !sorted.contains(&self.key.id()) {
            return Err(StepError::Refused(format!(
                "operator {} is not in the quorum",
                self.key.id()
            )));
        }
        Ok(sorted)
    }

    /// The leaf, if the key covers it: a leaf in a gap between its ranges, or past them, has no key.
    fn leaf(&self, leaf: u32) -> Result<u32, StepError> {
        match self.key.covers(leaf) {
            true => Ok(leaf),
            false => Err(StepError::Refused(format!("leaf {leaf} has no key"))),
        }
    }

    /// Fails unless `rho` is the value of the commitment `c_e` of `leaf`.
    fn check_rho(&self, leaf: u32, rho: &Digest) -> Result<(), StepError> {
        let commitment = self.key.tree.commitment(self.leaf(leaf)?);
        match wots::commitment(&self.key.operator.public_parameter, leaf, *rho) == commitment {
            true => Ok(()),
            false => Err(StepError::Failed(
                "the randomizer value does not match its commitment".into(),
            )),
        }
    }

    /// The randomizer search of `(leaf, root)` from `rho`, from the cache if it holds it.
    fn grind(&self, leaf: u32, root: &Message, rho: &Digest) -> Result<Grind, StepError> {
        if let Some(grind) = self.grinds.lock().unwrap().get(&(leaf, *root)) {
            return Ok(*grind);
        }
        let grind = wots::grind(&self.key.operator.public_parameter, rho, leaf, root).map_err(StepError::Failed)?;
        let mut grinds = self.grinds.lock().unwrap();
        if grinds.len() >= GRINDS {
            grinds.clear();
        }
        grinds.insert((leaf, *root), grind);
        Ok(grind)
    }

    /// The chain addresses that round 2 opens: position `digits[l]` of each chain `l` below position 3.
    fn round2_inputs(leaf: u32, digits: &[usize; V]) -> Vec<Digest> {
        (0..V)
            .filter(|&chain| digits[chain] < 3)
            .map(|chain| prf_address(leaf, chain, digits[chain]))
            .collect()
    }

    /// The round-1 part of this operator for `ρ_e` in `quorum`, under the masks of `context`. It does not depend on
    /// the message and writes no record.
    pub fn round1_share(&self, leaf: u32, quorum: &[usize], context: &[u8; 32]) -> Result<Digest, StepError> {
        let quorum = self.quorum(quorum, true)?;
        self.leaf(leaf)?;
        let (group, operator) = (&self.key.group, &self.key.operator);
        let x = randomizer_address(leaf, 0);
        Ok(prawns::eval_masked(group, operator, &quorum, &[x], MASK_ROUND1, context)[0])
    }

    /// `ρ_e` from the round-1 parts of `quorum`, in the order of `quorum`, checked against `c_e`. An operator outside
    /// the quorum can combine too.
    pub fn combine_round1(&self, leaf: u32, quorum: &[usize], shares: &[Digest]) -> Result<Digest, StepError> {
        self.quorum(quorum, false)?;
        if shares.len() != quorum.len() {
            return Err(StepError::Invalid("one share for each quorum member".into()));
        }
        let rho = shares.iter().fold([0; 16], |rho, share| xor(rho, *share));
        self.check_rho(leaf, &rho)?;
        Ok(rho)
    }

    /// The round-2 part of this operator for `root` at `leaf` in `quorum`, 16 bytes for each chain below position 3.
    /// It checks `rho` against `c_e`, and records `root` at `leaf` before it computes a part: it refuses a leaf that
    /// holds another root. The record is written once for each `(leaf, root)`, whatever the quorum.
    pub fn round2_shares(
        &self,
        leaf: u32,
        root: &Message,
        quorum: &[usize],
        rho: &Digest,
    ) -> Result<Vec<u8>, StepError> {
        let quorum = self.quorum(quorum, true)?;
        self.check_rho(leaf, rho)?;
        record(&self.records, &format!("acknowledgement{leaf}"), root).map_err(StepError::Refused)?;
        let (_, digits) = self.grind(leaf, root, rho)?;
        let xs = Signer::round2_inputs(leaf, &digits);
        let (group, operator) = (&self.key.group, &self.key.operator);
        Ok(prawns::eval_masked(group, operator, &quorum, &xs, MASK, root).concat())
    }

    /// The signature of `root` at `leaf` from the round-2 parts of `quorum`, in the order of `quorum`. It unmasks the
    /// chain values with the public rows and checks the signature with the leanVM verifier.
    pub fn combine_round2(
        &self,
        leaf: u32,
        root: &Message,
        quorum: &[usize],
        rho: &Digest,
        shares: &[&[u8]],
    ) -> Result<Signature, StepError> {
        self.quorum(quorum, false)?;
        if shares.len() != quorum.len() {
            return Err(StepError::Invalid("one share for each quorum member".into()));
        }
        self.check_rho(leaf, rho)?;
        let (randomizer, digits) = self.grind(leaf, root, rho)?;
        let count = digits.iter().filter(|&&digit| digit < 3).count();
        if let Some(k) = shares.iter().position(|share| share.len() != 16 * count) {
            return Err(StepError::Invalid(format!(
                "the share of operator {} has {} bytes, not {}",
                quorum[k],
                shares[k].len(),
                16 * count
            )));
        }
        let cpk = self.key.tree.cpk(leaf);
        let mut opened = (0..count).map(|k| {
            shares.iter().fold([0; 16], |value, share| {
                xor(value, share[16 * k..16 * k + 16].try_into().unwrap())
            })
        });
        // As in `prawns::sign`: position 3 is the public chain end, position 0 is `F(X_0)` itself, and positions 1 and
        // 2 unmask the published row.
        let sigma: Vec<Digest> = (0..V)
            .map(|chain| match digits[chain] {
                3 => cpk[chain][2],
                0 => opened.next().unwrap(),
                position => xor(cpk[chain][position - 1], opened.next().unwrap()),
            })
            .collect();
        let signature = [
            &leaf.to_le_bytes()[..],
            &randomizer,
            &sigma.concat(),
            &self.key.tree.path(leaf),
        ]
        .concat();
        match wots::verify(&self.key.public_key(), root, &signature) {
            true => Ok(signature.try_into().unwrap()),
            false => Err(StepError::Failed("the signature does not verify".into())),
        }
    }
}

#[cfg(test)]
mod tests {
    use std::thread;
    use std::time::Duration;

    use rand::rngs::StdRng;
    use rand::{Rng, SeedableRng};

    use crate::dealer;
    use crate::node::net;
    use crate::node::store::tests::{TempDir, temp_dirs};
    use crate::prawns::Group;
    use crate::ranges::Ranges;
    use crate::signer::{KeyShare, ThresholdSigner};
    use crate::steps::*;

    /// Key shares of 8 dealt keys at `t`-of-`(2t - 1)`, from their directories.
    fn dealt(t: usize) -> Vec<TempDir> {
        dealt_shape(2 * t - 1, t)
    }

    /// Key shares of 8 dealt keys at `t`-of-`n`, from their directories.
    fn dealt_shape(n: usize, t: usize) -> Vec<TempDir> {
        let (dirs, group, rng) = (temp_dirs(n), Group::shape(n, t).unwrap(), &mut StdRng::from_os_rng());
        let (all_seeds, k_ij) = dealer::secrets(&group, rng);
        dealer::deal(
            &dirs,
            &group,
            rng.random(),
            &all_seeds,
            &k_ij,
            &Ranges::prefix(8).unwrap(),
        );
        dirs
    }

    fn steps(dirs: &[TempDir], records: &str) -> Vec<Signer> {
        dirs.iter()
            .map(|dir| Signer::new(KeyShare::from_prawns(dir).unwrap(), &dir.join(records)).unwrap())
            .collect()
    }

    /// The signature of `root` at `leaf` by the steps of `quorum`, as one combiner would run them.
    fn step_sign(signers: &[Signer], leaf: u32, root: &Message, quorum: &[usize]) -> Result<Signature, StepError> {
        let context = [7; 32];
        let round1: Vec<Digest> = quorum
            .iter()
            .map(|&j| signers[j].round1_share(leaf, quorum, &context))
            .collect::<Result<_, _>>()?;
        let rho = signers[0].combine_round1(leaf, quorum, &round1)?;
        let round2: Vec<Vec<u8>> = quorum
            .iter()
            .map(|&j| signers[j].round2_shares(leaf, root, quorum, &rho))
            .collect::<Result<_, _>>()?;
        let round2: Vec<&[u8]> = round2.iter().map(Vec::as_slice).collect();
        signers[quorum[quorum.len() - 1]].combine_round2(leaf, root, quorum, &rho, &round2)
    }

    fn quorums(n: usize, t: usize) -> Vec<Vec<usize>> {
        (0..1u32 << n)
            .filter(|set| set.count_ones() as usize == t)
            .map(|set| (0..n).filter(|j| set >> j & 1 == 1).collect())
            .collect()
    }

    #[test]
    fn the_steps_give_the_signature_of_the_networked_signer_at_2_of_3_3_of_5_and_3_of_4() {
        for (n, t) in [(3, 2), (5, 3), (4, 3)] {
            let dirs = dealt_shape(n, t);
            let signers = steps(&dirs, "step-records");
            let networked: Vec<ThresholdSigner> = dirs
                .iter()
                .zip(net::memory(n))
                .map(|(dir, network)| {
                    let key = KeyShare::from_prawns(dir).unwrap();
                    ThresholdSigner::new(key, &dir.join("records"), network, Duration::from_secs(600)).unwrap()
                })
                .collect();
            let public_key = signers[0].key().public_key();
            for (leaf, quorum) in [0, 3, 7].into_iter().zip(quorums(n, t)) {
                let root = [leaf as u8 + 0x21; 32];
                let signature = step_sign(&signers, leaf, &root, &quorum).unwrap();
                assert!(wots::verify(&public_key, &root, &signature));
                assert!(!wots::verify(&public_key, &[0; 32], &signature));
                let expected = networked[quorum[0]]
                    .submit_with_quorum(leaf, root, &quorum)
                    .wait()
                    .unwrap();
                assert_eq!(signature, expected, "{t}-of-{n}, leaf {leaf}");
            }
        }
    }

    #[test]
    fn every_quorum_gives_one_signature_and_an_operator_outside_combines_it() {
        let dirs = dealt(3);
        let signers = steps(&dirs, "records");
        let (leaf, root) = (5, [9; 32]);
        let all = quorums(5, 3);
        let signatures: Vec<Signature> = all
            .iter()
            .map(|quorum| step_sign(&signers, leaf, &root, quorum).unwrap())
            .collect();
        assert!(signatures.iter().all(|signature| *signature == signatures[0]));
        // Operator 4 is outside the quorum `[0, 1, 2]` and combines both rounds.
        let quorum = [0, 1, 2];
        let round1: Vec<Digest> = quorum
            .iter()
            .map(|&j| signers[j].round1_share(leaf, &quorum, &[1; 32]).unwrap())
            .collect();
        let rho = signers[4].combine_round1(leaf, &quorum, &round1).unwrap();
        let round2: Vec<Vec<u8>> = quorum
            .iter()
            .map(|&j| signers[j].round2_shares(leaf, &root, &quorum, &rho).unwrap())
            .collect();
        let round2: Vec<&[u8]> = round2.iter().map(Vec::as_slice).collect();
        assert_eq!(
            signers[4].combine_round2(leaf, &root, &quorum, &rho, &round2),
            Ok(signatures[0])
        );
    }

    #[test]
    fn round_1_parts_of_two_contexts_or_two_quorums_do_not_combine() {
        let dirs = dealt(3);
        let signers = steps(&dirs, "records");
        let (leaf, quorum) = (2, [0, 2, 4]);
        let parts = |context: [u8; 32]| -> Vec<Digest> {
            quorum
                .iter()
                .map(|&j| signers[j].round1_share(leaf, &quorum, &context).unwrap())
                .collect()
        };
        let (a, b) = (parts([1; 32]), parts([2; 32]));
        assert!(signers[1].combine_round1(leaf, &quorum, &a).is_ok());
        assert_eq!(
            signers[1].combine_round1(leaf, &quorum, &b),
            signers[1].combine_round1(leaf, &quorum, &a)
        );
        let mixed = [a[0], a[1], b[2]];
        let mismatch = Err(StepError::Failed(
            "the randomizer value does not match its commitment".into(),
        ));
        assert_eq!(signers[1].combine_round1(leaf, &quorum, &mixed), mismatch);
        // The part of operator 0 for another quorum does not combine with the parts for `quorum`.
        let other = signers[0].round1_share(leaf, &[0, 1, 2], &[1; 32]).unwrap();
        assert_eq!(signers[1].combine_round1(leaf, &quorum, &[other, a[1], a[2]]), mismatch);
        // A round-1 part is not the round-2 style part of the same input, which the masks of the message take.
        let x = randomizer_address(leaf, 0);
        let key = signers[0].key();
        let round2_style = prawns::eval(&key.group, &key.operator, &quorum, &[x], &[1; 32])[0];
        assert_ne!(round2_style, a[0]);
    }

    #[test]
    fn an_operator_that_signed_a_root_at_a_leaf_refuses_another_root_there_after_a_restart() {
        let dirs = dealt(2);
        let (leaf, quorum, a, b) = (4, [0, 1], [0xa; 32], [0xb; 32]);
        let signers = steps(&dirs, "records");
        let signature = step_sign(&signers, leaf, &a, &quorum).unwrap();
        let rho = {
            let parts: Vec<Digest> = quorum
                .iter()
                .map(|&j| signers[j].round1_share(leaf, &quorum, &[0; 32]).unwrap())
                .collect();
            signers[0].combine_round1(leaf, &quorum, &parts).unwrap()
        };
        let refused = Err(StepError::Refused(format!(
            "acknowledgement{leaf} holds another message or an incomplete record"
        )));
        assert_eq!(signers[0].round2_shares(leaf, &b, &quorum, &rho), refused);
        drop(signers);
        let again = steps(&dirs, "records");
        assert_eq!(again[0].round2_shares(leaf, &b, &quorum, &rho), refused);
        assert_eq!(again[1].round2_shares(leaf, &b, &[1, 2], &rho), refused);
        // Operator 2 has no record at the leaf, so it alone gives a part; the quorum of 2 still needs another.
        assert!(again[2].round2_shares(leaf, &b, &[1, 2], &rho).is_ok());
        assert_eq!(step_sign(&again, leaf, &a, &quorum), Ok(signature));
        // A wrong `rho`, a leaf with no key and a quorum without the operator are refused before any record.
        let wrong = xor(rho, [1; 16]);
        assert!(matches!(
            again[0].round2_shares(6, &b, &quorum, &wrong),
            Err(StepError::Failed(_))
        ));
        assert!(!dirs[0].join("records/acknowledgement6").exists());
        assert_eq!(
            again[0].round2_shares(8, &b, &quorum, &rho),
            Err(StepError::Refused("leaf 8 has no key".into()))
        );
        assert_eq!(
            again[0].round1_share(1, &[1, 2], &[0; 32]),
            Err(StepError::Refused("operator 0 is not in the quorum".into()))
        );
        assert!(matches!(
            again[0].round1_share(1, &[0, 0], &[0; 32]),
            Err(StepError::Invalid(_))
        ));
    }

    #[test]
    fn round_2_for_several_quorums_of_one_leaf_and_root_writes_and_syncs_the_record_once() {
        use crate::node::store::io_counts;
        let dirs = dealt(3);
        let signers = steps(&dirs, "records");
        let (leaf, root) = (6, [0x66; 32]);
        let rho = |quorum: &[usize]| {
            let parts: Vec<Digest> = quorum
                .iter()
                .map(|&j| signers[j].round1_share(leaf, quorum, &[3; 32]).unwrap())
                .collect();
            signers[0].combine_round1(leaf, quorum, &parts).unwrap()
        };
        let record = dirs[0].join("records/acknowledgement6");
        let before = io_counts::get();
        for quorum in [[0, 1, 2], [0, 2, 4], [0, 3, 4]] {
            assert!(signers[0].round2_shares(leaf, &root, &quorum, &rho(&quorum)).is_ok());
            // The record is durable before the part leaves.
            assert_eq!(std::fs::read(&record).unwrap(), root);
        }
        let after = io_counts::get();
        assert_eq!((after.0 - before.0, after.1 - before.1), (1, 1));
        // Another root at the leaf is still refused, with no write.
        let refused = signers[0].round2_shares(leaf, &[0x67; 32], &[0, 1, 2], &rho(&[0, 1, 2]));
        assert!(matches!(refused, Err(StepError::Refused(_))));
        assert_eq!(io_counts::get(), after);
    }

    #[test]
    fn the_steps_run_concurrently_on_many_threads() {
        let dirs = dealt(2);
        let signers = steps(&dirs, "records");
        let public_key = signers[0].key().public_key();
        thread::scope(|s| {
            for leaf in 0..8 {
                let signers = &signers;
                s.spawn(move || {
                    let root = [leaf as u8; 32];
                    let signature = step_sign(signers, leaf, &root, &[0, 2]).unwrap();
                    assert!(wots::verify(&public_key, &root, &signature));
                });
            }
        });
    }
}
