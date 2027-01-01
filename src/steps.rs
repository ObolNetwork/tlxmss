//! This module splits the PRAWNS signing of [`crate::prawns::sign`] into stateless steps, so a client with its own
//! transport and its own agreement, such as the consensus of a DV client, drives the rounds.
//!
//! - Round 1 opens `ρ_e = F(A_rnd(e))`. Its part does not depend on the message: its masks take the tag
//!   [`MASK_ROUND1`] and a context of [`ROUND1_CONTEXT_LEN`] bytes that the caller chooses, in place of the message. A caller binds the
//!   context to the agreement step that releases the part, as a consensus instance and round, so that parts of two
//!   steps do not combine.
//! - [`Signer::combine_round1`] checks the combined value against the commitment `c_e` of the key.
//! - Round 2 opens the chain values for the codeword of `(ρ_e, m)`, with the masks of [`crate::prawns::eval`] bound to
//!   `m`, as the networked signer does. So both give the same signature for the same `(e, m)`.
//! - [`Signer::round2_shares`] first records `(e, m)` durably in the leaf guard of its partition ([`crate::guard`]): a
//!   constant-size record per partition of the key (one per layout region) of a base, a window of 64 leaves above it
//!   and the last `(leaf, root)`. It refuses another message at a used leaf and any leaf below the window. A guard is
//!   written and synced once for a `(leaf, root)`: round 2 for another quorum of the same `(leaf, root)`, as a client that tries several quorums runs
//!   it, finds it in the window and does no I/O. [`Signer::round1_share`] consults the same guard, with no I/O: it
//!   refuses a leaf below the window and a partition that awaits its recovery fence or is exhausted.
//! - A signer opens its records in a [`Mode`] that the caller states: provision after the ceremony, resume on every
//!   restart, recover when the records are lost or stale. Missing records never enable signing: a resume refuses them,
//!   and a recovery keeps every partition disabled for both rounds until the caller raises its floor (the fence). The
//!   records bind to the share and its public data (group public key, the signer-input digest of the cache root and
//!   identity, leaves, layout and search version, operator index, partition), and the signer holds an exclusive lock on the directory while it lives: the signer owns the
//!   single-writer rule.
//! - A signer opened without the cache ([`Signer::open_proved`]) takes each commitment by an SSZ proof against the
//!   cache's `hash_tree_root` pinned from the lock, and releases no round-2 part at a leaf before it holds a verified
//!   one ([`StepError::NoCommitment`]).
//! - The steps hold no state of a signing, except a cache of the randomizer searches and, without the cache, the
//!   bounded verified commitments.
//! - Combining needs no secret: [`Combiner`] checks `ρ_e`, combines both rounds and verifies the signature from the
//!   public cache and the clear fields of a keystore alone (the group public key, `t`, `n` and the leaves). It never
//!   decrypts a share, so a DV client that only combines holds no key material. A [`Signer`] combines with the same
//!   code.
//!
//! - One-offs ([`crate::layout::OneOff`]) sign at fixed leaves: the proof of possession at 0, the deposit proof at 1,
//!   the exit at 2. The guard already gives their policy: an identical re-sign is idempotent and another message at a
//!   used leaf is refused, so the deposit proof is signed once and the canonical messages never twice. For a key
//!   whose keystore names a layout, [`Signer::round2_shares`] refuses the spare leaves from 3: a re-bind of the
//!   deposit proof there goes only through [`Signer::one_off_shares`] with [`OneOffRequest::Rebind`], the explicit
//!   flag, and is recorded in the one-off partition's record like any leaf.
//!
//! Release a round-1 part only once the message at the key is fixed, as `doc/sign.md`, 4.1, asks: with a value of
//! `ρ_e`, a quorum of parts of round 2 for any message gives a signature, and only the records keep an honest operator
//! to one message.

use std::collections::HashMap;
use std::path::{Path, PathBuf};
use std::sync::Mutex;

use crate::cache::{Cache, ProofError};
pub use crate::guard::Mode;
use crate::guard::{Identity, LeafGuard};
use crate::interchange::{self, Imported};
use crate::keystore::{CacheId, Keystore, Origin};
use crate::layout::{self, DEPOSIT_PROOF_LEAF, FIRST_SPARE_LEAF, OneOff, POP_LEAF, REBIND_LAST_LEAF};
use crate::prawns::{self, MASK, MASK_ROUND1};
use crate::ranges::Ranges;
use crate::signer::{KeyShare, PublicTree, Signature};
use crate::wots::{
    self, Digest, MESSAGE_LEN, Message, N, PrfInput, PublicKey, Randomizer, V, prf_address, randomizer_address, xor,
};

/// The error of a step.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum StepError {
    /// A malformed argument: a quorum that is not `t` distinct operators, a share of the wrong size.
    Invalid(String),
    /// A request that this operator refuses: a leaf with no key, a quorum without this operator, or a leaf that holds
    /// another root. A retry cannot help.
    Refused(String),
    /// The shares do not give a value that matches the commitment, or a signature that verifies; or a commitment proof
    /// that does not verify.
    Failed(String),
    /// A signer without a cache holds no verified commitment for the leaf yet: it releases nothing for round 2 until the
    /// caller supplies the leaf's proof ([`Signer::add_proof`]), then the same call can be retried.
    NoCommitment(String),
}

impl std::fmt::Display for StepError {
    fn fmt(&self, f: &mut std::fmt::Formatter) -> std::fmt::Result {
        match self {
            StepError::Invalid(reason) => write!(f, "invalid: {reason}"),
            StepError::Refused(reason) => write!(f, "refused: {reason}"),
            StepError::Failed(reason) => write!(f, "failed: {reason}"),
            StepError::NoCommitment(reason) => write!(f, "no commitment: {reason}"),
        }
    }
}

impl std::error::Error for StepError {}

/// The randomizer and the chain positions of a `(leaf, root)`.
type Grind = (Randomizer, [usize; V]);

/// The bytes of the context of a round-1 part. The masks take it padded with zeros to [`MESSAGE_LEN`] bytes, so the
/// mask inputs of both rounds have one length, under two tags.
pub const ROUND1_CONTEXT_LEN: usize = 32;

/// The searches that the cache keeps at most, a bound on its memory.
const GRINDS: usize = 1024;

/// A cache of the randomizer searches.
#[derive(Default)]
struct Grinds(Mutex<HashMap<(u32, Message), Grind>>);

/// The public side of the steps of a key: what combining reads. It holds no secret.
#[derive(Clone, Copy)]
pub(crate) struct Public<'a> {
    public_key: PublicKey,
    threshold: usize,
    operators: usize,
    tree: &'a PublicTree,
    grinds: &'a Grinds,
}

impl Public<'_> {
    /// The quorum sorted, if it is `t` distinct operators below `n`.
    fn quorum(&self, quorum: &[usize]) -> Result<Vec<usize>, StepError> {
        let (n, t) = (self.operators, self.threshold);
        let mut sorted = quorum.to_vec();
        sorted.sort();
        sorted.dedup();
        if sorted.len() != quorum.len() || sorted.len() != t || sorted.iter().any(|&j| j >= n) {
            return Err(StepError::Invalid(format!(
                "the quorum must be {t} distinct operators below {n}"
            )));
        }
        Ok(sorted)
    }

    /// The leaf, if the key covers it: a leaf in a gap between its ranges, or past them, has no key.
    fn leaf(&self, leaf: u32) -> Result<u32, StepError> {
        match self.tree.ranges().contains(leaf) {
            true => Ok(leaf),
            false => Err(StepError::Refused(format!("leaf {leaf} has no key"))),
        }
    }

    /// The parameter `P` of the key, the second part of the public key.
    fn parameter(&self) -> Digest {
        wots::pk_parameter(&self.public_key)
    }

    /// Fails unless `rho` is the value of the commitment `c_e` of `leaf`.
    pub(crate) fn check_rho(&self, leaf: u32, rho: &Digest) -> Result<(), StepError> {
        let commitment = self.tree.commitment(self.leaf(leaf)?).ok_or_else(|| {
            StepError::NoCommitment(format!("no verified commitment of leaf {leaf}: supply its proof"))
        })?;
        match wots::commitment(&self.parameter(), leaf, *rho) == commitment {
            true => Ok(()),
            false => Err(StepError::Failed(
                "the randomizer value does not match its commitment".into(),
            )),
        }
    }

    /// The randomizer search of `(leaf, root)` from `rho`, from the cache if it holds it.
    fn grind(&self, leaf: u32, root: &Message, rho: &Digest) -> Result<Grind, StepError> {
        if let Some(grind) = self.grinds.0.lock().unwrap().get(&(leaf, *root)) {
            return Ok(*grind);
        }
        let root_of_key = wots::pk_root(&self.public_key);
        let grind = wots::grind(&self.parameter(), &root_of_key, rho, leaf, root).map_err(StepError::Failed)?;
        let mut grinds = self.grinds.0.lock().unwrap();
        if grinds.len() >= GRINDS {
            grinds.clear();
        }
        grinds.insert((leaf, *root), grind);
        Ok(grind)
    }

    /// `ρ_e` from the round-1 parts of `quorum`, in the order of `quorum`, checked against `c_e`.
    pub(crate) fn combine_round1(&self, leaf: u32, quorum: &[usize], shares: &[Digest]) -> Result<Digest, StepError> {
        self.quorum(quorum)?;
        if shares.len() != quorum.len() {
            return Err(StepError::Invalid("one share for each quorum member".into()));
        }
        let rho = shares.iter().fold([0; N], |rho, share| xor(rho, *share));
        self.check_rho(leaf, &rho)?;
        Ok(rho)
    }

    /// The signature of `root` at `leaf` from the round-2 parts of `quorum`, in the order of `quorum`. It unmasks the
    /// chain values with the public rows and checks the signature with the leanVM verifier.
    pub(crate) fn combine_round2(
        &self,
        leaf: u32,
        root: &Message,
        quorum: &[usize],
        rho: &Digest,
        shares: &[&[u8]],
    ) -> Result<Signature, StepError> {
        self.quorum(quorum)?;
        if !self.tree.has_rows() {
            return Err(StepError::Refused(
                "a signer without a cache does not combine round 2: a combiner holds the cache".into(),
            ));
        }
        if shares.len() != quorum.len() {
            return Err(StepError::Invalid("one share for each quorum member".into()));
        }
        self.check_rho(leaf, rho)?;
        let (randomizer, digits) = self.grind(leaf, root, rho)?;
        let count = digits.iter().filter(|&&digit| digit < 3).count();
        if let Some(k) = shares.iter().position(|share| share.len() != N * count) {
            return Err(StepError::Invalid(format!(
                "the share of operator {} has {} bytes, not {}",
                quorum[k],
                shares[k].len(),
                N * count
            )));
        }
        let cpk = self.tree.cpk(leaf);
        let mut opened = (0..count).map(|k| {
            shares.iter().fold([0; N], |value, share| {
                xor(value, share[N * k..N * k + N].try_into().unwrap())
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
        let signature = wots::signature(
            leaf,
            &[&randomizer[..], &sigma.concat()].concat(),
            &self.tree.path(leaf),
        );
        match wots::verify(&self.public_key, root, &signature) {
            true => Ok(signature.try_into().unwrap()),
            false => Err(StepError::Failed("the signature does not verify".into())),
        }
    }
}

/// The fields of a key that the operators agreed and signed at the ceremony, as a DV client's cluster lock pins them:
/// the group public key, the SHA-256 of the public cache, the shape and the leaves. A keystore's own `cache.sha256`
/// only shows that the keystore and the cache came together; a pin from the signed lock shows that they are the ones
/// the operators agreed. [`Combiner::open_pinned`] and [`Signer::open_pinned`] refuse a keystore or a cache that differs
/// from it in any field, before they read the cache.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Pin {
    pub public_key: PublicKey,
    pub cache_checksum: [u8; 32],
    /// The SSZ `hash_tree_root` of the cache, which every operator signed in the lock.
    pub cache_root: [u8; 32],
    pub threshold: usize,
    pub operators: usize,
    pub ranges: Ranges,
    /// Who made the key, as the lock records it: a keystore of another origin is refused ([`Origin::check`]).
    pub origin: Origin,
}

impl Pin {
    /// The pin of a keystore's own clear fields, for a validator client that trusts its keystore and holds no cluster
    /// lock: the DV client checks the lock (its node signatures and the key's origin) and the validator client pins
    /// what its own key ceremony wrote. A pin from the keystore shows nothing that the keystore does not; its use is
    /// [`Signer::open_proved`], which takes the cache's `hash_tree_root` from the pin. So `cache.hash_tree_root` is
    /// required, and the key's origin is the keystore's, accepted as written. A keystore from another key fails
    /// closed later: its commitment proofs do not verify against its own root.
    pub fn from_keystore(keystore: &Keystore) -> Result<Pin, String> {
        keystore.check_version_scheme()?;
        let public = keystore.public()?;
        let cache_root = public
            .cache
            .hash_tree_root
            .ok_or("the keystore has no cache.hash_tree_root, so it cannot pin itself for commitment proofs")?;
        Ok(Pin {
            public_key: public.pubkey,
            cache_checksum: public.cache.sha256,
            cache_root,
            threshold: public.threshold as usize,
            operators: public.operators as usize,
            ranges: public.leaves.ranges()?,
            origin: public.origin,
        })
    }

    /// Fails unless the clear fields of a keystore are the pinned ones.
    #[allow(clippy::too_many_arguments)]
    fn check(
        &self,
        public_key: &PublicKey,
        cache_checksum: &[u8; 32],
        cache_root: Option<&[u8; 32]>,
        threshold: u32,
        operators: u32,
        ranges: &Ranges,
        origin: Origin,
    ) -> Result<(), String> {
        origin.check(self.origin)?;
        let differs = |field: &str| Err(format!("the keystore {field} differs from the pinned one"));
        if *public_key != self.public_key {
            return differs("pubkey");
        }
        if *cache_checksum != self.cache_checksum {
            return differs("cache.sha256");
        }
        if cache_root.is_some_and(|root| *root != self.cache_root) {
            return differs("cache.hash_tree_root");
        }
        if (threshold as usize, operators as usize) != (self.threshold, self.operators) {
            return differs("shape");
        }
        if *ranges != self.ranges {
            return differs("leaves");
        }
        Ok(())
    }
}

/// The combining of a key from public data alone: the clear fields of its keystore and its public cache. It checks
/// `ρ_e`, combines the parts of both rounds of any quorum and verifies the signature, as [`Signer`] does, and holds no
/// key share.
pub struct Combiner {
    public_key: PublicKey,
    threshold: usize,
    operators: usize,
    tree: PublicTree,
    grinds: Grinds,
}

impl Combiner {
    /// The combiner of the key of the keystore JSON `public`, with its cache. `public` may be the keystore itself or
    /// its public part, the keystore without `crypto`: only the clear fields `version`, `scheme`, `pubkey`,
    /// `threshold`, `operators`, `leaves` and `cache` are read, and `crypto` may be absent or anything. It runs steps
    /// 1, 3 and 4 of the ERC's Loading, as [`KeyShare::from_keystore`] does: the size and SHA-256 of the cache must be
    /// those of `cache`, its header must have the ranges `leaves` and the halves of `pubkey`, and its chain ends must
    /// give the root.
    pub fn open(public: &Path, cache: &Path) -> Result<Combiner, String> {
        let json = std::fs::read_to_string(public).map_err(|error| format!("{}: {error}", public.display()))?;
        Combiner::from_json(&json, cache)
    }

    /// [`Combiner::open`] that first checks the clear fields of the keystore against `pin`, the fields of the key in
    /// the operator-signed cluster lock: so the cache must hash to the pinned checksum, whatever the keystore says.
    pub fn open_pinned(public: &Path, cache: &Path, pin: &Pin) -> Result<Combiner, String> {
        let json = std::fs::read_to_string(public).map_err(|error| format!("{}: {error}", public.display()))?;
        Combiner::from_json_pinned(&json, cache, Some(pin))
    }

    /// [`Combiner::open`] with the JSON text in place of its path.
    pub fn from_json(json: &str, cache: &Path) -> Result<Combiner, String> {
        Combiner::from_json_pinned(json, cache, None)
    }

    /// [`Combiner::open_pinned`] with the JSON text in place of its path, and the pin optional.
    pub fn from_json_pinned(json: &str, cache: &Path, pin: Option<&Pin>) -> Result<Combiner, String> {
        Combiner::from_json_checked(json, cache, pin, pin.map_or(Origin::Ceremony, |pin| pin.origin))
    }

    /// [`Combiner::open`] of a key of the origin `expected`, [`Origin::Dealer`] for a dealer's key: the unpinned
    /// opens expect a key ceremony's and refuse a dealer's.
    pub fn open_expecting(public: &Path, cache: &Path, expected: Origin) -> Result<Combiner, String> {
        let json = std::fs::read_to_string(public).map_err(|error| format!("{}: {error}", public.display()))?;
        Combiner::from_json_checked(&json, cache, None, expected)
    }

    fn from_json_checked(json: &str, cache: &Path, pin: Option<&Pin>, expected: Origin) -> Result<Combiner, String> {
        let fields = Keystore::combine_fields(json)?;
        fields.origin.check(expected)?;
        if let Some(pin) = pin {
            pin.check(
                &fields.pubkey,
                &fields.cache.sha256,
                fields.cache.hash_tree_root.as_ref(),
                fields.threshold,
                fields.operators,
                &fields.leaves,
                fields.origin,
            )?;
        }
        let (n, t) = (fields.operators as usize, fields.threshold as usize);
        if !(1..=31).contains(&n) || !(1..=n).contains(&t) {
            return Err(format!("the keystore shape {t}-of-{n} is not in 1 <= t <= n <= 31"));
        }
        // The pinned root, which the cache must give whatever the keystore says.
        let id = CacheId {
            hash_tree_root: pin.map(|pin| pin.cache_root).or(fields.cache.hash_tree_root),
            ..fields.cache
        };
        let cache = Cache::open(cache, &fields.pubkey, &id, &fields.leaves)?;
        Ok(Combiner {
            public_key: fields.pubkey,
            threshold: t,
            operators: n,
            tree: PublicTree::Cache(cache),
            grinds: Grinds::default(),
        })
    }

    pub(crate) fn public(&self) -> Public<'_> {
        Public {
            public_key: self.public_key,
            threshold: self.threshold,
            operators: self.operators,
            tree: &self.tree,
            grinds: &self.grinds,
        }
    }

    /// The group public key `P || root`.
    pub fn public_key(&self) -> PublicKey {
        self.public_key
    }

    pub fn threshold(&self) -> usize {
        self.threshold
    }

    pub fn operators(&self) -> usize {
        self.operators
    }

    /// The leaves that can sign.
    pub fn ranges(&self) -> &Ranges {
        self.tree.ranges()
    }

    /// Fails unless `rho` is the value of the commitment `c_e` of `leaf`.
    pub fn check_rho(&self, leaf: u32, rho: &Digest) -> Result<(), StepError> {
        self.public().check_rho(leaf, rho)
    }

    /// The SSZ `hash_tree_root` of the cache, which the open computed (and checked against the pin, if any).
    pub fn cache_root(&self) -> [u8; 32] {
        let PublicTree::Cache(cache) = &self.tree else {
            unreachable!("a combiner holds a cache")
        };
        cache.hash_tree_root()
    }

    /// The commitment proof of `leaf` against [`Combiner::cache_root`], [`crate::cache::CommitmentProof::bytes`]:
    /// `52 + 32 d` bytes for `d = ceil(log2 L)` and `L` leaves. It refuses a leaf with no key, and fails if the cache
    /// file changed after the open.
    pub fn commitment_proof(&self, leaf: u32) -> Result<Vec<u8>, StepError> {
        let PublicTree::Cache(cache) = &self.tree else {
            unreachable!("a combiner holds a cache")
        };
        self.public().leaf(leaf)?;
        cache.proof(leaf).map(|proof| proof.bytes()).map_err(StepError::Failed)
    }

    /// As [`Signer::combine_round1`].
    pub fn combine_round1(&self, leaf: u32, quorum: &[usize], shares: &[Digest]) -> Result<Digest, StepError> {
        self.public().combine_round1(leaf, quorum, shares)
    }

    /// As [`Signer::combine_round2`].
    pub fn combine_round2(
        &self,
        leaf: u32,
        root: &Message,
        quorum: &[usize],
        rho: &Digest,
        shares: &[&[u8]],
    ) -> Result<Signature, StepError> {
        self.public().combine_round2(leaf, root, quorum, rho, shares)
    }
}

/// Fails unless the clear fields of `keystore` are those of `pin`.
fn check_pin(keystore: &Keystore, pin: &Pin) -> Result<(), String> {
    let public = keystore.public()?;
    pin.check(
        &public.pubkey,
        &public.cache.sha256,
        public.cache.hash_tree_root.as_ref(),
        public.threshold,
        public.operators,
        &public.leaves.ranges()?,
        public.origin,
    )
}

/// A one-off of [`Signer::one_off_shares`]: a fixed leaf of the one-off region ([`OneOff`]).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum OneOffRequest {
    /// The EIP-8483 proof of possession at leaf 0, a canonical message.
    ProofOfPossession,
    /// The EIP-8394 deposit proof of possession at leaf 1 ([`crate::deposit::message`]): signed once, again only for
    /// the identical configuration.
    DepositProof,
    /// The voluntary exit at leaf 2, a canonical message.
    Exit,
    /// The explicit flag of a re-bind: a deposit proof of a different configuration at the spare leaf `3 + spare`, at
    /// most [`REBIND_LAST_LEAF`]. The caller names the leaf, so all operators sign at the same one whatever their
    /// records hold. It is refused for a key with no deposit proof at leaf 1, and for a proof that a one-off leaf holds
    /// already; it warns [`layout::REBIND_WARNING`].
    Rebind { spare: u32 },
}

impl OneOffRequest {
    /// The kind of the one-off.
    pub fn kind(self) -> OneOff {
        match self {
            OneOffRequest::ProofOfPossession => OneOff::ProofOfPossession,
            OneOffRequest::DepositProof => OneOff::DepositProof,
            OneOffRequest::Exit => OneOff::Exit,
            OneOffRequest::Rebind { spare } => OneOff::Spare(spare),
        }
    }

    /// The leaf of the one-off, for both rounds; a re-bind past [`REBIND_LAST_LEAF`] is refused.
    pub fn leaf(self) -> Result<u32, StepError> {
        match self.kind().leaf() {
            Some(leaf) if leaf <= REBIND_LAST_LEAF => Ok(leaf),
            _ => Err(StepError::Refused(format!(
                "a re-bind takes a spare leaf from {FIRST_SPARE_LEAF} to {REBIND_LAST_LEAF}"
            ))),
        }
    }
}

/// The round-2 part of a one-off, with its leaf and the warning that the caller must show, if any.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct OneOffShares {
    pub leaf: u32,
    pub shares: Vec<u8>,
    /// [`layout::REBIND_WARNING`] for a re-bind.
    pub warning: Option<&'static str>,
}

/// The signing steps of one operator: its key share and its leaf records.
pub struct Signer {
    key: KeyShare,
    records: PathBuf,
    guard: LeafGuard,
    grinds: Grinds,
}

impl Signer {
    /// The steps of `key`, with the leaf records in `records`, opened as `mode` says ([`LeafGuard::open`]).
    pub fn new(key: KeyShare, records: &Path, mode: Mode) -> Result<Signer, String> {
        let identity = Identity {
            public_key: key.public_key(),
            operator: key.id() as u32,
            public_data: key.inputs,
            grind: wots::GRIND_VERSION,
        };
        let guard = LeafGuard::open(records, key.tree.ranges(), &identity, mode)?;
        Ok(Signer {
            key,
            records: records.to_path_buf(),
            guard,
            grinds: Grinds::default(),
        })
    }

    /// The steps of the key share of a keystore with its cache, as `export` writes them. It expects a key ceremony's
    /// keystore and refuses a dealer's ([`Signer::open_expecting`]).
    pub fn open(keystore: &Path, password: &str, cache: &Path, records: &Path, mode: Mode) -> Result<Signer, String> {
        Signer::open_pinned(keystore, password, cache, records, None, mode)
    }

    /// [`Signer::open`] of a key of the origin `expected`: [`Origin::Dealer`] imports the keystore of
    /// [`crate::dealer`], whose records the dealer provisioned, so its first open is a [`Mode::Resume`].
    pub fn open_expecting(
        keystore: &Path,
        password: &str,
        cache: &Path,
        records: &Path,
        expected: Origin,
        mode: Mode,
    ) -> Result<Signer, String> {
        let keystore = Keystore::read(keystore)?;
        Signer::new(
            KeyShare::from_keystore_rooted(&keystore, password, cache, None, expected)?,
            records,
            mode,
        )
    }

    /// [`Signer::open`] that first checks the clear fields of the keystore against `pin`, if any: the fields of the key
    /// in the operator-signed cluster lock. A validator client imports a share with the pin of its lock.
    pub fn open_pinned(
        keystore: &Path,
        password: &str,
        cache: &Path,
        records: &Path,
        pin: Option<&Pin>,
        mode: Mode,
    ) -> Result<Signer, String> {
        let keystore = Keystore::read(keystore)?;
        if let Some(pin) = pin {
            check_pin(&keystore, pin)?;
        }
        let root = pin.map(|pin| pin.cache_root);
        let expected = pin.map_or(Origin::Ceremony, |pin| pin.origin);
        Signer::new(
            KeyShare::from_keystore_rooted(&keystore, password, cache, root, expected)?,
            records,
            mode,
        )
    }

    /// The steps of the key share of a keystore **without its cache**: a signer-only open. It takes the cache's
    /// `hash_tree_root` from `pin`, the fields of the key in the operator-signed lock, which it requires, and checks
    /// the keystore against every pinned field, its `cache.hash_tree_root` among them; a keystore without that field
    /// does not support proofs and is refused. The signer then takes each commitment with a proof against the pinned
    /// root ([`Signer::add_proof`]) and releases no round-2 part at a leaf before it holds one. The leaf records bind
    /// the same signer-input digest as a signer that reads the cache, so the two are interchangeable for a key.
    pub fn open_proved(
        keystore: &Path,
        password: &str,
        records: &Path,
        pin: &Pin,
        mode: Mode,
    ) -> Result<Signer, String> {
        let keystore = Keystore::read(keystore)?;
        check_pin(&keystore, pin)?;
        Signer::new(
            KeyShare::from_keystore_proved(&keystore, password, pin.cache_root, pin.origin)?,
            records,
            mode,
        )
    }

    /// The SSZ `hash_tree_root` of the cache the commitments come from: the one the open computed, or the pinned one
    /// for a signer-only open; none for a key from the files of the ceremony.
    pub fn cache_root(&self) -> Option<[u8; 32]> {
        self.key.tree.cache_root()
    }

    /// Whether the signer holds no cache and takes commitments by proof.
    pub fn proved(&self) -> bool {
        matches!(self.key.tree, PublicTree::Proved(_))
    }

    /// Takes the commitment proof of `leaf` ([`crate::cache::CommitmentProof::bytes`]) for a signer without a cache.
    /// It refuses ([`StepError::Refused`]) a leaf with no key, one that its leaf guard closes, and one it did not ask
    /// a proof for (by a round-1 part, or a round 2 that found no commitment): an unsolicited proof grants nothing. It
    /// fails ([`StepError::Failed`]) a proof that does not verify against the pinned root. Neither writes a record nor
    /// changes a kept commitment. A signer that reads the cache needs no proof and refuses one.
    pub fn add_proof(&self, leaf: u32, proof: &[u8]) -> Result<(), StepError> {
        let PublicTree::Proved(proved) = &self.key.tree else {
            return Err(StepError::Refused(
                "this signer reads the cache and takes no proof".into(),
            ));
        };
        self.public().leaf(leaf)?;
        self.guard.check_open(leaf).map_err(StepError::Refused)?;
        proved.add(leaf, proof).map(|_| ()).map_err(|error| match error {
            ProofError::Refused(reason) => StepError::Refused(reason),
            ProofError::Failed(reason) => StepError::Failed(reason),
        })
    }

    /// Asks for the proof of `leaf`, for a signer without a cache.
    fn solicit(&self, leaf: u32) {
        if let PublicTree::Proved(proved) = &self.key.tree {
            proved.solicit(leaf);
        }
    }

    pub fn key(&self) -> &KeyShare {
        &self.key
    }

    /// The directory of the leaf records.
    pub fn records(&self) -> &Path {
        &self.records
    }

    /// The EIP-8559 file of the key's used leaves on the chain of `genesis_validators_root`
    /// ([`crate::interchange`]): every partition of the records, a pending or exhausted one whole. Export only while
    /// this signer signs nothing: a leaf signed after the export is missing from the file.
    pub fn export_8559(&self, genesis_validators_root: &[u8; 32]) -> String {
        interchange::write(
            &self.key.public_key(),
            genesis_validators_root,
            &self.guard.used_ranges(),
        )
    }

    /// Imports the EIP-8559 file `json` into the records, a union: every partition that is not exhausted is pending,
    /// durably (recovery level 1), a duty partition with its floor past the highest imported leaf in it, the one-off
    /// region with exactly the imported leaves marked used, until the caller installs its fence
    /// ([`LeafGuard::raise_floor`]). No leaf is reopened. It refuses ([`StepError::Refused`]) a file of another format
    /// version or chain, or without an item of this key, and changes nothing then. The result counts the blocks and
    /// attestations of the file, which the records cannot hold: the validator client imports them.
    pub fn import_8559(&self, genesis_validators_root: &[u8; 32], json: &str) -> Result<Imported, StepError> {
        let imported = interchange::read(json, &self.key.public_key(), genesis_validators_root)?;
        self.guard.import_used(&imported.ranges);
        Ok(imported)
    }

    /// The leaves of the one-off region of the key's layout that the key covers, ascending; none for a key whose
    /// keystore names no layout ([`crate::dealer::one_off_leaves`]).
    pub fn one_off_leaves(&self) -> Vec<u32> {
        crate::dealer::one_off_leaves(self.key.ranges(), self.key.layout())
    }

    /// Writes `ρ_e` of the one-off leaves to the new file `path` in the format of a deal
    /// ([`crate::dealer::RHO_FILE`]), so a key ceremony leaves the same files as a dealer and a first one-off needs
    /// round 2 only. The host gets the values from a round 1 of a quorum of the operators for each leaf right after the
    /// ceremony ([`Signer::round1_share`], [`Signer::combine_round1`]); `rhos` must hold exactly
    /// [`Signer::one_off_leaves`], in order. Each value is checked against its commitment (a signer without the cache
    /// needs the leaf's proof first) before anything is written. [`StepError::Refused`] for a key without one-off
    /// leaves, [`StepError::Invalid`] for other leaves, [`StepError::Failed`] for a value that does not open its
    /// commitment or a write that fails.
    pub fn write_one_off_rho(&self, rhos: &[(u32, Digest)], path: &Path) -> Result<(), StepError> {
        let leaves = self.one_off_leaves();
        if leaves.is_empty() {
            return Err(StepError::Refused(
                "the key names no layout, or covers no one-off leaf".into(),
            ));
        }
        if !rhos.iter().map(|(leaf, _)| *leaf).eq(leaves.iter().copied()) {
            return Err(StepError::Invalid(format!(
                "the values must be of the one-off leaves {leaves:?}, in order"
            )));
        }
        for (leaf, rho) in rhos {
            self.public().check_rho(*leaf, rho)?;
        }
        crate::dealer::write_rho_file(path, &self.key.public_key(), rhos).map_err(StepError::Failed)
    }

    /// The leaf guard of the records.
    pub fn guard(&self) -> &LeafGuard {
        &self.guard
    }

    pub(crate) fn public(&self) -> Public<'_> {
        Public {
            public_key: self.key.public_key(),
            threshold: self.key.threshold(),
            operators: self.key.operators(),
            tree: &self.key.tree,
            grinds: &self.grinds,
        }
    }

    #[cfg(test)]
    pub(crate) fn check_rho_for_test(&self, leaf: u32, rho: &Digest) -> Result<(), StepError> {
        self.public().check_rho(leaf, rho)
    }

    /// The quorum sorted, if it is `t` distinct operators below `n` with this operator.
    fn member_quorum(&self, quorum: &[usize]) -> Result<Vec<usize>, StepError> {
        let sorted = self.public().quorum(quorum)?;
        if !sorted.contains(&self.key.id()) {
            return Err(StepError::Refused(format!(
                "operator {} is not in the quorum",
                self.key.id()
            )));
        }
        Ok(sorted)
    }

    /// The chain addresses that round 2 opens: position `digits[l]` of each chain `l` below position 3.
    fn round2_inputs(leaf: u32, digits: &[usize; V]) -> Vec<PrfInput> {
        (0..V)
            .filter(|&chain| digits[chain] < 3)
            .map(|chain| prf_address(leaf, chain, digits[chain]))
            .collect()
    }

    /// The round-1 part of this operator for `ρ_e` in `quorum`, under the masks of `context`. It does not depend on
    /// the message and writes no record, but it refuses what the leaf guard closes: a range that awaits its recovery
    /// fence, and a leaf below the window of its range.
    pub fn round1_share(
        &self,
        leaf: u32,
        quorum: &[usize],
        context: &[u8; ROUND1_CONTEXT_LEN],
    ) -> Result<Digest, StepError> {
        let quorum = self.member_quorum(quorum)?;
        self.public().leaf(leaf)?;
        self.guard.check_open(leaf).map_err(StepError::Refused)?;
        let (group, operator) = (&self.key.group, &self.key.operator);
        let x = randomizer_address(leaf);
        let mut padded = [0; MESSAGE_LEN];
        padded[..ROUND1_CONTEXT_LEN].copy_from_slice(context);
        self.solicit(leaf);
        Ok(prawns::eval_masked(group, operator, &quorum, &[x], MASK_ROUND1, &padded)[0])
    }

    /// `ρ_e` from the round-1 parts of `quorum`, in the order of `quorum`, checked against `c_e`. An operator outside
    /// the quorum can combine too; it is [`Combiner::combine_round1`], which needs no secret.
    pub fn combine_round1(&self, leaf: u32, quorum: &[usize], shares: &[Digest]) -> Result<Digest, StepError> {
        self.public().combine_round1(leaf, quorum, shares)
    }

    /// Fails unless `rho` is the value of the commitment `c_e` of `leaf`, writing nothing: a caller can check `ρ` before
    /// it writes its own records, then call [`Signer::round2_shares`], which checks it again. A signer without a cache
    /// that holds no verified commitment for the leaf returns [`StepError::NoCommitment`] and asks for its proof.
    pub fn check_rho(&self, leaf: u32, rho: &Digest) -> Result<(), StepError> {
        let result = self.public().check_rho(leaf, rho);
        if matches!(result, Err(StepError::NoCommitment(_))) {
            self.solicit(leaf);
        }
        result
    }

    /// The round-2 part of this operator for `root` at `leaf` in `quorum`, `N` bytes for each chain below position 3.
    /// It checks `rho` against `c_e`, and records `root` at `leaf` before it computes a part: it refuses a leaf that
    /// holds another root. The record is written once for each `(leaf, root)`, whatever the quorum. For a key whose
    /// keystore names a layout it refuses the spare one-off leaves, which only [`Signer::one_off_shares`] signs.
    pub fn round2_shares(
        &self,
        leaf: u32,
        root: &Message,
        quorum: &[usize],
        rho: &Digest,
    ) -> Result<Vec<u8>, StepError> {
        self.key.check_spare(leaf).map_err(StepError::Refused)?;
        self.round2_at(leaf, root, quorum, rho)
    }

    /// The round-2 part of the one-off `request` for `root` in `quorum`, at its fixed leaf ([`OneOffRequest::leaf`],
    /// where round 1 ran). The proof of possession, the deposit proof and the exit are [`Signer::round2_shares`] at
    /// leaves 0, 1 and 2: the guard refuses another root at a used leaf and repeats an identical one, so the
    /// deposit proof is signed once. A re-bind ([`OneOffRequest::Rebind`]) reads the one-off partition's record: it
    /// is refused unless leaf 1 holds another deposit proof, and refused for a proof that leaf 1 or another spare holds
    /// already; it then signs at the spare leaf, which the record keeps, and returns [`layout::REBIND_WARNING`]. Sign
    /// one-offs from the same records every time: the policy is only as good as the record it reads.
    ///
    /// A tool also checks the chain before it signs a deposit proof: it refuses if the EIP-8394 registry shows the key
    /// occupied or preregistered, or the chain a pending deposit or a validator for it. The records cannot see those.
    pub fn one_off_shares(
        &self,
        request: OneOffRequest,
        root: &Message,
        quorum: &[usize],
        rho: &Digest,
    ) -> Result<OneOffShares, StepError> {
        let leaf = request.leaf()?;
        let refuse = |reason: String| Err(StepError::Refused(reason));
        let warning = match request {
            OneOffRequest::ProofOfPossession | OneOffRequest::Exit => None,
            OneOffRequest::DepositProof => {
                let region = self.one_off_record()?;
                match region.root(DEPOSIT_PROOF_LEAF) {
                    Some(bound) if bound != *root => {
                        return refuse(format!(
                            "leaf {DEPOSIT_PROOF_LEAF} holds another deposit proof: a key proves one configuration; \
                             a different one needs a new key, or an explicit re-bind at a spare leaf"
                        ));
                    }
                    _ => None,
                }
            }
            OneOffRequest::Rebind { .. } => {
                let region = self.one_off_record()?;
                match region.root(DEPOSIT_PROOF_LEAF) {
                    None => {
                        return refuse(format!(
                            "leaf {DEPOSIT_PROOF_LEAF} holds no deposit proof: sign it there; a re-bind is only for \
                             a key that holds one"
                        ));
                    }
                    Some(bound) if bound == *root => {
                        return refuse(format!(
                            "leaf {DEPOSIT_PROOF_LEAF} holds this deposit proof: re-sign it there"
                        ));
                    }
                    Some(_) => {}
                }
                let held = (FIRST_SPARE_LEAF..=REBIND_LAST_LEAF)
                    .find(|&spare| spare != leaf && region.root(spare) == Some(*root));
                if let Some(spare) = held {
                    return refuse(format!("spare leaf {spare} holds this deposit proof: re-sign it there"));
                }
                Some(layout::REBIND_WARNING)
            }
        };
        let shares = self.round2_at(leaf, root, quorum, rho)?;
        Ok(OneOffShares { leaf, shares, warning })
    }

    /// The record of the one-off partition, while it still shows the fixed leaves and the re-bind spares: a window
    /// that slid past leaf 1 cannot show a deposit proof.
    fn one_off_record(&self) -> Result<crate::guard::Region, StepError> {
        let region = self.guard.state(POP_LEAF).map_err(StepError::Refused)?;
        match region.first == POP_LEAF && region.base <= u64::from(DEPOSIT_PROOF_LEAF) {
            true => Ok(region),
            false => Err(StepError::Refused(format!(
                "the one-off record no longer shows leaf {DEPOSIT_PROOF_LEAF}: its window starts at {}",
                region.base
            ))),
        }
    }

    fn round2_at(&self, leaf: u32, root: &Message, quorum: &[usize], rho: &Digest) -> Result<Vec<u8>, StepError> {
        let quorum = self.member_quorum(quorum)?;
        let public = self.public();
        // A missing commitment returns before the record: a signer without a cache asks for the proof and releases
        // nothing, and the caller retries once it has supplied it.
        if let Err(error) = public.check_rho(leaf, rho) {
            if matches!(error, StepError::NoCommitment(_)) {
                self.solicit(leaf);
            }
            return Err(error);
        }
        self.guard.acquire(leaf, root).map_err(StepError::Refused)?;
        let (_, digits) = public.grind(leaf, root, rho)?;
        let xs = Signer::round2_inputs(leaf, &digits);
        let (group, operator) = (&self.key.group, &self.key.operator);
        Ok(prawns::eval_masked(group, operator, &quorum, &xs, MASK, root).concat())
    }

    /// The signature of `root` at `leaf` from the round-2 parts of `quorum`, in the order of `quorum`. It unmasks the
    /// chain values with the public rows and checks the signature with the leanVM verifier: it is
    /// [`Combiner::combine_round2`], which needs no secret.
    pub fn combine_round2(
        &self,
        leaf: u32,
        root: &Message,
        quorum: &[usize],
        rho: &Digest,
        shares: &[&[u8]],
    ) -> Result<Signature, StepError> {
        self.public().combine_round2(leaf, root, quorum, rho, shares)
    }
}

#[cfg(test)]
pub(crate) mod tests {
    use std::path::{Path, PathBuf};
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
    pub(crate) fn dealt_shape(n: usize, t: usize) -> Vec<TempDir> {
        dealt_ranges(n, t, &Ranges::prefix(8).unwrap())
    }

    /// Key shares of dealt keys at `t`-of-`n` over `ranges`, from their directories.
    fn dealt_ranges(n: usize, t: usize, ranges: &Ranges) -> Vec<TempDir> {
        let (dirs, group, rng) = (temp_dirs(n), Group::shape(n, t).unwrap(), &mut StdRng::from_os_rng());
        let (all_seeds, k_ij) = dealer::secrets(&group, rng);
        dealer::deal(&dirs, &group, rng.random(), &all_seeds, &k_ij, ranges);
        dirs
    }

    pub(crate) static PASSWORD: std::sync::LazyLock<String> =
        std::sync::LazyLock::new(|| crate::test_passwords::password("combiner"));

    /// The keystore and the cache of each key share, exported next to it.
    pub(crate) fn exported(dirs: &[TempDir]) -> Vec<(PathBuf, PathBuf)> {
        let fast = crate::keystore::Kdf::Scrypt { log_n: 4, r: 8, p: 1 };
        dirs.iter()
            .map(|dir| {
                let (keystore, cache) = (dir.join("keystore.json"), dir.join("cache.ssz"));
                crate::signer::export(dir, &PASSWORD, fast, 1, &keystore, &cache).unwrap();
                (keystore, cache)
            })
            .collect()
    }

    /// The JSON of an edited keystore with its checksum sealed again under [`PASSWORD`], as a writer with the password
    /// would: a signer then opens it and the checks behind the checksum see the edit.
    pub(crate) fn resealed(json: serde_json::Value) -> String {
        let mut keystore: crate::keystore::Keystore = serde_json::from_value(json).unwrap();
        keystore.reseal(&PASSWORD);
        serde_json::to_string(&keystore).unwrap()
    }

    /// The JSON of a keystore whose `crypto` is `crypto`, or absent for `None`.
    pub(crate) fn with_crypto(keystore: &Path, crypto: Option<serde_json::Value>) -> String {
        let mut json: serde_json::Value = serde_json::from_str(&std::fs::read_to_string(keystore).unwrap()).unwrap();
        match crypto {
            Some(crypto) => json["crypto"] = crypto,
            None => {
                json.as_object_mut().unwrap().remove("crypto");
            }
        }
        json.to_string()
    }

    /// The public variants of a keystore that a combiner opens: the keystore itself, one with a `crypto` of the right
    /// shape and random bytes, one with a `crypto` that is not even an object, and one without `crypto`.
    fn public_variants(keystore: &Path) -> Vec<String> {
        let json: serde_json::Value = serde_json::from_str(&std::fs::read_to_string(keystore).unwrap()).unwrap();
        let mut random = json["crypto"].clone();
        let length = random["cipher"]["message"].as_str().unwrap().len() / 2;
        random["cipher"]["message"] = hex::encode((0..length).map(|_| rand::random::<u8>()).collect::<Vec<_>>()).into();
        random["checksum"]["message"] = hex::encode(rand::random::<[u8; 32]>()).into();
        vec![
            std::fs::read_to_string(keystore).unwrap(),
            with_crypto(keystore, Some(random)),
            with_crypto(keystore, Some("garbage".into())),
            with_crypto(keystore, None),
        ]
    }

    fn steps(dirs: &[TempDir], records: &str) -> Vec<Signer> {
        steps_as(dirs, records, Mode::Provision)
    }

    fn steps_as(dirs: &[TempDir], records: &str, mode: Mode) -> Vec<Signer> {
        dirs.iter()
            .map(|dir| Signer::new(KeyShare::from_prawns(dir).unwrap(), &dir.join(records), mode).unwrap())
            .collect()
    }

    /// The signature of `root` at `leaf` by the steps of `quorum`, as one combiner would run them.
    fn step_sign(signers: &[Signer], leaf: u32, root: &Message, quorum: &[usize]) -> Result<Signature, StepError> {
        let context = [7; ROUND1_CONTEXT_LEN];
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
    fn the_steps_give_the_signature_of_the_networked_signer_at_2_of_3_3_of_5_3_of_4_4_of_6_and_4_of_7() {
        for (n, t) in [(3, 2), (5, 3), (4, 3), (6, 4), (7, 4)] {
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
                let root = [leaf as u8 + 0x21; MESSAGE_LEN];
                let signature = step_sign(&signers, leaf, &root, &quorum).unwrap();
                assert!(wots::verify(&public_key, &root, &signature));
                assert!(!wots::verify(&public_key, &[0; MESSAGE_LEN], &signature));
                let expected = networked[quorum[0]]
                    .submit_with_quorum(leaf, root, &quorum)
                    .wait()
                    .unwrap();
                assert_eq!(signature, expected, "{t}-of-{n}, leaf {leaf}");
            }
        }
    }

    #[test]
    fn every_quorum_of_a_dealt_key_at_4_of_6_4_of_7_and_5_of_7_gives_one_signature() {
        for (n, t) in [(6, 4), (7, 4), (7, 5)] {
            let dirs = dealt_shape(n, t);
            let signers = steps(&dirs, "records");
            let public_key = signers[0].key().public_key();
            let (leaf, root) = (4, [0x5a; MESSAGE_LEN]);
            let signatures: Vec<Signature> = quorums(n, t)
                .iter()
                .map(|quorum| step_sign(&signers, leaf, &root, quorum).unwrap())
                .collect();
            assert!(wots::verify(&public_key, &root, &signatures[0]), "{t}-of-{n}");
            assert!(
                signatures.iter().all(|signature| *signature == signatures[0]),
                "{t}-of-{n}"
            );
        }
    }

    #[test]
    fn every_quorum_gives_one_signature_and_an_operator_outside_combines_it() {
        let dirs = dealt(3);
        let signers = steps(&dirs, "records");
        let (leaf, root) = (5, [9; MESSAGE_LEN]);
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
            .map(|&j| {
                signers[j]
                    .round1_share(leaf, &quorum, &[1; ROUND1_CONTEXT_LEN])
                    .unwrap()
            })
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
        let parts = |context: [u8; ROUND1_CONTEXT_LEN]| -> Vec<Digest> {
            quorum
                .iter()
                .map(|&j| signers[j].round1_share(leaf, &quorum, &context).unwrap())
                .collect()
        };
        let (a, b) = (parts([1; ROUND1_CONTEXT_LEN]), parts([2; ROUND1_CONTEXT_LEN]));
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
        let other = signers[0]
            .round1_share(leaf, &[0, 1, 2], &[1; ROUND1_CONTEXT_LEN])
            .unwrap();
        assert_eq!(signers[1].combine_round1(leaf, &quorum, &[other, a[1], a[2]]), mismatch);
        // A round-1 part is not the round-2 style part of the same input, which the masks of the message take.
        let x = randomizer_address(leaf);
        let key = signers[0].key();
        let round2_style = prawns::eval(&key.group, &key.operator, &quorum, &[x], &[1; MESSAGE_LEN])[0];
        assert_ne!(round2_style, a[0]);
    }

    #[test]
    fn an_operator_that_signed_a_root_at_a_leaf_refuses_another_root_there_after_a_restart() {
        let dirs = dealt(2);
        let (leaf, quorum, a, b) = (4, [0, 1], [0xa; MESSAGE_LEN], [0xb; MESSAGE_LEN]);
        let signers = steps(&dirs, "records");
        let signature = step_sign(&signers, leaf, &a, &quorum).unwrap();
        let rho = {
            let parts: Vec<Digest> = quorum
                .iter()
                .map(|&j| {
                    signers[j]
                        .round1_share(leaf, &quorum, &[0; ROUND1_CONTEXT_LEN])
                        .unwrap()
                })
                .collect();
            signers[0].combine_round1(leaf, &quorum, &parts).unwrap()
        };
        let refused = Err(StepError::Refused(format!("leaf {leaf} holds another root")));
        assert_eq!(signers[0].round2_shares(leaf, &b, &quorum, &rho), refused);
        drop(signers);
        let again = steps_as(&dirs, "records", Mode::Resume);
        assert_eq!(again[0].round2_shares(leaf, &b, &quorum, &rho), refused);
        assert_eq!(again[1].round2_shares(leaf, &b, &[1, 2], &rho), refused);
        // Operator 2 has no record at the leaf, so it alone gives a part; the quorum of 2 still needs another.
        assert!(again[2].round2_shares(leaf, &b, &[1, 2], &rho).is_ok());
        assert_eq!(step_sign(&again, leaf, &a, &quorum), Ok(signature));
        // A wrong `rho`, a leaf with no key and a quorum without the operator are refused before any record.
        let wrong = xor(rho, [1; N]);
        assert!(matches!(
            again[0].round2_shares(6, &b, &quorum, &wrong),
            Err(StepError::Failed(_))
        ));
        assert_eq!(again[0].guard().state(6).unwrap().root(6), None);
        assert_eq!(
            again[0].round2_shares(8, &b, &quorum, &rho),
            Err(StepError::Refused("leaf 8 has no key".into()))
        );
        assert_eq!(
            again[0].round1_share(1, &[1, 2], &[0; ROUND1_CONTEXT_LEN]),
            Err(StepError::Refused("operator 0 is not in the quorum".into()))
        );
        assert!(matches!(
            again[0].round1_share(1, &[0, 0], &[0; ROUND1_CONTEXT_LEN]),
            Err(StepError::Invalid(_))
        ));
    }

    #[test]
    fn a_signer_opens_its_records_only_in_the_mode_that_fits_them() {
        let dirs = dealt(2);
        let (leaf, quorum, root) = (5, [0, 1], [0x55; MESSAGE_LEN]);
        // A resume before any provision, or after a wipe, refuses: missing records never enable signing.
        let key = || KeyShare::from_prawns(&dirs[0]).unwrap();
        let records = dirs[0].join("records");
        assert!(
            Signer::new(key(), &records, Mode::Resume)
                .err()
                .unwrap()
                .contains("missing")
        );
        let signers = steps(&dirs, "records");
        // A second handle on the records of a live one is refused.
        assert!(
            Signer::new(key(), &records, Mode::Resume)
                .err()
                .unwrap()
                .contains("another signer")
        );
        let signature = step_sign(&signers, leaf, &root, &quorum).unwrap();
        drop(signers);
        // The records of operator 1 under operator 0's share: the wrong records directory.
        let error = Signer::new(key(), &dirs[1].join("records"), Mode::Resume)
            .err()
            .unwrap();
        assert!(error.contains("the record is of operator 1, not 0"), "{error}");
        std::fs::remove_dir_all(&records).unwrap();
        assert!(
            Signer::new(key(), &records, Mode::Resume)
                .err()
                .unwrap()
                .contains("missing")
        );
        // A recovery refuses both rounds until the fence, then signs at or above the floor only.
        let signers = steps_as(&dirs, "records", Mode::Recover);
        let refused = |result: Result<_, StepError>| match result {
            Err(StepError::Refused(reason)) => reason,
            other => panic!("{other:?}"),
        };
        assert!(
            refused(
                signers[0]
                    .round1_share(leaf, &quorum, &[0; ROUND1_CONTEXT_LEN])
                    .map(|_| ())
            )
            .contains("recovery fence")
        );
        let rho = {
            // The value of rho from operators that kept their records, as a peer would send it.
            let fresh: Vec<Signer> = dirs
                .iter()
                .map(|dir| {
                    Signer::new(KeyShare::from_prawns(dir).unwrap(), &dir.join("other"), Mode::Provision).unwrap()
                })
                .collect();
            let parts: Vec<Digest> = quorum
                .iter()
                .map(|&j| fresh[j].round1_share(leaf, &quorum, &[0; ROUND1_CONTEXT_LEN]).unwrap())
                .collect();
            fresh[0].combine_round1(leaf, &quorum, &parts).unwrap()
        };
        assert!(refused(signers[0].round2_shares(leaf, &root, &quorum, &rho).map(|_| ())).contains("recovery fence"));
        for signer in &signers {
            signer.guard().raise_floor(0, (leaf + 1).into()).unwrap();
        }
        assert!(
            refused(
                signers[0]
                    .round1_share(leaf, &quorum, &[0; ROUND1_CONTEXT_LEN])
                    .map(|_| ())
            )
            .contains("below the window")
        );
        assert!(refused(signers[0].round2_shares(leaf, &root, &quorum, &rho).map(|_| ())).contains("below the window"));
        let after = step_sign(&signers, leaf + 1, &root, &quorum).unwrap();
        assert_ne!(after, signature);
        drop(signers);
        // Fenced, the records resume.
        let signers = steps_as(&dirs, "records", Mode::Resume);
        assert_eq!(step_sign(&signers, leaf + 1, &root, &quorum), Ok(after));
    }

    #[test]
    fn round_2_for_several_quorums_of_one_leaf_and_root_writes_and_syncs_the_record_once() {
        use crate::guard::Region;
        use crate::node::store::io_counts;
        let dirs = dealt(3);
        let signers = steps(&dirs, "records");
        let (leaf, root) = (6, [0x66; MESSAGE_LEN]);
        let rho = |quorum: &[usize]| {
            let parts: Vec<Digest> = quorum
                .iter()
                .map(|&j| signers[j].round1_share(leaf, quorum, &[3; ROUND1_CONTEXT_LEN]).unwrap())
                .collect();
            signers[0].combine_round1(leaf, quorum, &parts).unwrap()
        };
        let before = io_counts::get();
        for quorum in [[0, 1, 2], [0, 2, 4], [0, 3, 4]] {
            assert!(signers[0].round2_shares(leaf, &root, &quorum, &rho(&quorum)).is_ok());
            // The record is durable before the part leaves: a guard opened afresh from the directory holds it.
            let identity = Identity {
                public_key: signers[0].key().public_key(),
                operator: 0,
                public_data: signers[0].key().inputs,
                grind: wots::GRIND_VERSION,
            };
            let state = Region::load(
                &dirs[0].join("records"),
                signers[0].key().tree.ranges(),
                &identity,
                leaf,
            )
            .unwrap()
            .unwrap();
            assert_eq!(state.root(leaf), Some(root));
        }
        let after = io_counts::get();
        assert_eq!((after.0 - before.0, after.1 - before.1), (1, 1));
        // Another root at the leaf is still refused, with no write.
        let refused = signers[0].round2_shares(leaf, &[0x67; MESSAGE_LEN], &[0, 1, 2], &rho(&[0, 1, 2]));
        assert!(matches!(refused, Err(StepError::Refused(_))));
        assert_eq!(io_counts::get(), after);
    }

    /// Times the signing steps of one 3-of-4 key over 64 attestation leaves: each signer's round-1 share and round-2
    /// shares (with its durable leaf record), the combiner's work from public data, and the verify. Not a pass/fail
    /// check: `cargo test --release --lib signing_step_timings -- --ignored --nocapture`.
    #[test]
    #[ignore = "timing run, prints per-step percentiles"]
    fn signing_step_timings() {
        use std::time::Instant;
        let first = 1u32 << 24;
        let count = 64u32;
        let ranges = Ranges::canonical(vec![(0, 15), (first, first + count - 1)]).unwrap();
        let dirs = dealt_ranges(4, 3, &ranges);
        let files = exported(&dirs);
        let signers: Vec<Signer> = files
            .iter()
            .zip(&dirs)
            .map(|((keystore, cache), dir)| {
                Signer::open(keystore, &PASSWORD, cache, &dir.join("records"), Mode::Provision).unwrap()
            })
            .collect();
        let public_key = signers[0].key().public_key();
        let combiner = Combiner::from_json(&public_variants(&files[3].0)[0], &files[3].1).unwrap();
        let quorum = vec![0usize, 1, 2];
        let (mut r1, mut c1, mut r2, mut c2, mut ver) = (vec![], vec![], vec![], vec![], vec![]);
        for leaf in first..first + count {
            let root = [(leaf & 0xff) as u8 ^ 0x5a; MESSAGE_LEN];
            let t0 = Instant::now();
            let round1: Vec<Digest> = quorum
                .iter()
                .map(|&j| {
                    signers[j]
                        .round1_share(leaf, &quorum, &[5; ROUND1_CONTEXT_LEN])
                        .unwrap()
                })
                .collect();
            r1.push(t0.elapsed().as_secs_f64() * 1e3 / 3.0);
            let t0 = Instant::now();
            let rho = combiner.combine_round1(leaf, &quorum, &round1).unwrap();
            combiner.check_rho(leaf, &rho).unwrap();
            c1.push(t0.elapsed().as_secs_f64() * 1e3);
            let t0 = Instant::now();
            let round2: Vec<Vec<u8>> = quorum
                .iter()
                .map(|&j| signers[j].round2_shares(leaf, &root, &quorum, &rho).unwrap())
                .collect();
            r2.push(t0.elapsed().as_secs_f64() * 1e3 / 3.0);
            let round2: Vec<&[u8]> = round2.iter().map(Vec::as_slice).collect();
            let t0 = Instant::now();
            let signature = combiner.combine_round2(leaf, &root, &quorum, &rho, &round2).unwrap();
            c2.push(t0.elapsed().as_secs_f64() * 1e3);
            let t0 = Instant::now();
            assert!(wots::verify(&public_key, &root, &signature));
            ver.push(t0.elapsed().as_secs_f64() * 1e3);
        }
        let stat = |name: &str, v: &mut Vec<f64>| {
            v.sort_by(|a, b| a.partial_cmp(b).unwrap());
            let p = |q: f64| v[((v.len() as f64 - 1.0) * q).round() as usize];
            println!(
                "TIMING {name}: p50 {:.3} ms, p95 {:.3} ms, max {:.3} ms (n={})",
                p(0.5),
                p(0.95),
                p(1.0),
                v.len()
            );
        };
        stat("round 1 share, per signer", &mut r1);
        stat("combine round 1 + check rho (combiner)", &mut c1);
        stat("round 2 shares incl. durable leaf record, per signer", &mut r2);
        stat("combine round 2 (combiner, public data)", &mut c2);
        stat("verify (leanVM verifier)", &mut ver);
    }

    #[test]
    fn a_combiner_from_public_data_alone_gives_the_signature_of_the_signers() {
        let multi = Ranges::canonical(vec![(0, 3), ((1 << 24) + 100, (1 << 24) + 103)]).unwrap();
        for (n, t, ranges, cases) in [
            (
                4,
                3,
                Ranges::prefix(8).unwrap(),
                vec![(0, vec![0, 1, 2]), (5, vec![1, 2, 3]), (7, vec![0, 1, 3])],
            ),
            (3, 2, multi, vec![(2, vec![0, 1]), ((1 << 24) + 103, vec![1, 2])]),
        ] {
            let dirs = dealt_ranges(n, t, &ranges);
            let files = exported(&dirs);
            let signers: Vec<Signer> = files
                .iter()
                .zip(&dirs)
                .map(|((keystore, cache), dir)| {
                    Signer::open(keystore, &PASSWORD, cache, &dir.join("records"), Mode::Provision).unwrap()
                })
                .collect();
            let public_key = signers[0].key().public_key();
            // The combiner of each operator, from each public variant of its keystore, with no password.
            let combiners: Vec<Combiner> = files
                .iter()
                .flat_map(|(keystore, cache)| {
                    public_variants(keystore)
                        .into_iter()
                        .map(|json| Combiner::from_json(&json, cache).unwrap())
                })
                .collect();
            assert_eq!(combiners.len(), 4 * n);
            // A garbage `crypto` does not even parse as a keystore, so the signer could not load from it.
            assert!(Keystore::parse(&with_crypto(&files[0].0, Some("garbage".into()))).is_err());
            for combiner in &combiners {
                assert_eq!(
                    (
                        combiner.public_key(),
                        combiner.threshold(),
                        combiner.operators(),
                        combiner.ranges()
                    ),
                    (public_key, t, n, &ranges)
                );
            }
            for (leaf, quorum) in cases {
                let root = [leaf as u8 ^ 0x3c; MESSAGE_LEN];
                let round1: Vec<Digest> = quorum
                    .iter()
                    .map(|&j| {
                        signers[j]
                            .round1_share(leaf, &quorum, &[5; ROUND1_CONTEXT_LEN])
                            .unwrap()
                    })
                    .collect();
                let rho = signers[quorum[0]].combine_round1(leaf, &quorum, &round1).unwrap();
                let round2: Vec<Vec<u8>> = quorum
                    .iter()
                    .map(|&j| signers[j].round2_shares(leaf, &root, &quorum, &rho).unwrap())
                    .collect();
                let round2: Vec<&[u8]> = round2.iter().map(Vec::as_slice).collect();
                let signature = signers[quorum[0]]
                    .combine_round2(leaf, &root, &quorum, &rho, &round2)
                    .unwrap();
                assert!(wots::verify(&public_key, &root, &signature));
                for combiner in &combiners {
                    assert_eq!(combiner.combine_round1(leaf, &quorum, &round1), Ok(rho));
                    assert_eq!(combiner.check_rho(leaf, &rho), Ok(()));
                    assert_eq!(
                        combiner.combine_round2(leaf, &root, &quorum, &rho, &round2),
                        Ok(signature)
                    );
                }
            }
        }
    }

    #[test]
    fn a_combiner_refuses_a_wrong_rho_a_leaf_with_no_key_and_a_cache_or_keystore_that_does_not_match() {
        let dirs = dealt_shape(4, 3);
        let files = exported(&dirs);
        let (keystore, cache) = &files[0];
        let combiner = Combiner::open(keystore, cache).unwrap();
        let mismatch = Err(StepError::Failed(
            "the randomizer value does not match its commitment".into(),
        ));
        assert_eq!(combiner.check_rho(3, &[0; N]), mismatch);
        assert_eq!(
            combiner
                .combine_round1(3, &[0, 1, 2], &[[1; N], [2; N], [4; N]])
                .map(|_| ()),
            mismatch
        );
        assert_eq!(
            combiner.check_rho(8, &[0; N]),
            Err(StepError::Refused("leaf 8 has no key".into()))
        );
        assert!(matches!(
            combiner.combine_round1(3, &[0, 1], &[[0; N], [0; N]]),
            Err(StepError::Invalid(_))
        ));
        // A cache with one byte changed, the cache of another key, another scheme and leaves that are not the cache's.
        let tampered = dirs[0].join("tampered.ssz");
        let mut bytes = std::fs::read(cache).unwrap();
        let last = bytes.len() - 1;
        bytes[last] ^= 1;
        std::fs::write(&tampered, bytes).unwrap();
        assert!(Combiner::open(keystore, &tampered).is_err());
        let other = exported(&dealt_shape(4, 3));
        assert!(Combiner::open(keystore, &other[0].1).is_err());
        let json = std::fs::read_to_string(keystore).unwrap();
        assert!(
            Combiner::from_json(
                &json.replace(&format!("\"{}\"", crate::keystore::SCHEME), "\"leanxmss\""),
                cache
            )
            .is_err()
        );
        let mut value: serde_json::Value = serde_json::from_str(&json).unwrap();
        value["leaves"] = serde_json::json!([{"first": 0, "last": 3}]);
        assert!(Combiner::from_json(&value.to_string(), cache).is_err());
    }

    /// The pin of a key as its signed lock holds it.
    fn pin_of(keystore: &Path) -> Pin {
        let public = Keystore::read(keystore).unwrap().public().unwrap();
        Pin {
            public_key: public.pubkey,
            cache_checksum: public.cache.sha256,
            cache_root: public.cache.hash_tree_root.unwrap(),
            threshold: public.threshold as usize,
            operators: public.operators as usize,
            ranges: public.leaves.ranges().unwrap(),
            origin: public.origin,
        }
    }

    #[test]
    fn a_keystore_pins_itself_for_a_signer_only_open_and_needs_its_cache_root() {
        let dirs = dealt_shape(4, 3);
        let files = exported(&dirs);
        let (keystore, _) = &files[0];
        let read = Keystore::read(keystore).unwrap();
        // The pin of the keystore is the pin of the lock: the same fields, the keystore's origin among them.
        let pin = Pin::from_keystore(&read).unwrap();
        assert_eq!(pin, pin_of(keystore));
        let records = keystore.parent().unwrap().join("self-pinned");
        let signer = Signer::open_proved(keystore, &PASSWORD, &records, &pin, Mode::Provision).unwrap();
        assert!(signer.proved());
        assert_eq!(signer.cache_root(), Some(pin.cache_root));
        // The origin is the keystore's, as written: a dealer's keystore pins a dealer's origin.
        let mut dealer = read.clone();
        dealer.origin = Some(crate::keystore::DEALER_ORIGIN.into());
        assert_eq!(
            Pin::from_keystore(&dealer).unwrap().origin,
            crate::keystore::Origin::Dealer
        );
        // Without cache.hash_tree_root it cannot pin itself.
        let mut rootless = read.clone();
        rootless.cache.hash_tree_root = None;
        let error = Pin::from_keystore(&rootless).unwrap_err();
        assert!(error.contains("no cache.hash_tree_root"), "{error}");
        // A damaged clear field, another scheme or bad leaves refuse too.
        let mut damaged = read.clone();
        damaged.pubkey = "00".into();
        assert!(Pin::from_keystore(&damaged).is_err());
        let mut other = read.clone();
        other.scheme = "leanxmss".into();
        assert!(Pin::from_keystore(&other).is_err());
        let mut overlapping = read;
        overlapping.leaves = crate::keystore::Leaves(vec![
            crate::keystore::LeafRange { first: 0, last: 7 },
            crate::keystore::LeafRange { first: 4, last: 9 },
        ]);
        assert!(Pin::from_keystore(&overlapping).is_err());
    }

    #[test]
    fn a_pinned_open_refuses_a_replaced_cache_and_inconsistent_import_metadata() {
        use sha2::{Digest as _, Sha256};
        let dirs = dealt_shape(4, 3);
        let files = exported(&dirs);
        let (keystore, cache) = &files[0];
        let pin = pin_of(keystore);
        assert!(Combiner::open_pinned(keystore, cache, &pin).is_ok());
        let records = dirs[0].join("pinned-records");
        assert!(Signer::open_pinned(keystore, &PASSWORD, cache, &records, Some(&pin), Mode::Provision).is_ok());
        // A cache with its commitments changed and a keystore whose checksum was rewritten to match: the pair is
        // consistent, so only the pin catches it.
        let replaced = dirs[0].join("replaced.ssz");
        let mut bytes = std::fs::read(cache).unwrap();
        let last = bytes.len() - 1;
        bytes[last] ^= 1;
        std::fs::write(&replaced, &bytes).unwrap();
        let mut json: serde_json::Value = serde_json::from_str(&std::fs::read_to_string(keystore).unwrap()).unwrap();
        json["cache"]["sha256"] = hex::encode(Sha256::digest(&bytes)).into();
        json["cache"].as_object_mut().unwrap().remove("hash_tree_root");
        let rewritten = dirs[0].join("rewritten.json");
        std::fs::write(&rewritten, resealed(json)).unwrap();
        assert!(
            Combiner::open(&rewritten, &replaced).is_ok(),
            "the unpinned combiner takes the consistent pair"
        );
        let refused = Combiner::open_pinned(&rewritten, &replaced, &pin)
            .map(|_| ())
            .unwrap_err();
        assert_eq!(refused, "the keystore cache.sha256 differs from the pinned one");
        // The keystore and cache of another key, a consistent pair too.
        let other_dirs = dealt_shape(4, 3);
        let other = exported(&other_dirs);
        assert!(Combiner::open(&other[0].0, &other[0].1).is_ok());
        assert!(Combiner::open_pinned(&other[0].0, &other[0].1, &pin).is_err());
        assert!(Signer::open_pinned(&other[0].0, &PASSWORD, &other[0].1, &records, Some(&pin), Mode::Resume).is_err());
        // Import metadata that differs from the lock in one field.
        let mut wrong = pin.clone();
        wrong.threshold = 2;
        assert!(
            Combiner::open_pinned(keystore, cache, &wrong)
                .err()
                .unwrap()
                .contains("shape")
        );
        let mut wrong = pin.clone();
        wrong.ranges = Ranges::prefix(4).unwrap();
        assert!(
            Combiner::open_pinned(keystore, cache, &wrong)
                .err()
                .unwrap()
                .contains("leaves")
        );
        let mut wrong = pin.clone();
        wrong.public_key[0] ^= 1;
        assert!(
            Signer::open_pinned(keystore, &PASSWORD, cache, &records, Some(&wrong), Mode::Resume)
                .err()
                .unwrap()
                .contains("pubkey")
        );
        let mut wrong = pin;
        wrong.cache_checksum[0] ^= 1;
        assert!(Signer::open_pinned(keystore, &PASSWORD, cache, &records, Some(&wrong), Mode::Resume).is_err());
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
                    let root = [leaf as u8; MESSAGE_LEN];
                    let signature = step_sign(signers, leaf, &root, &[0, 2]).unwrap();
                    assert!(wots::verify(&public_key, &root, &signature));
                });
            }
        });
    }

    /// The signers of keystores exported from 3-of-4 dealt keys, with their caches, opened in `mode`.
    fn exported_signers(exported: &[(PathBuf, PathBuf)], records: &str, mode: Mode) -> Result<Vec<Signer>, String> {
        exported
            .iter()
            .map(|(keystore, cache)| {
                let records = keystore.parent().unwrap().join(records);
                Signer::open(keystore, &PASSWORD, cache, &records, mode)
            })
            .collect()
    }

    /// Overwrites, in place, the commitment of `leaf` (of a prefix key) in `cache` with that of `rho`.
    fn tamper_commitment(cache: &Path, public_key: &PublicKey, leaf: u32, rho: &Digest) {
        use std::os::unix::fs::FileExt;
        let commitment = wots::commitment(&wots::pk_parameter(public_key), leaf, *rho);
        let at = crate::cache::keys_start(1) + crate::cache::KEY_SIZE * (leaf as usize + 1) - N;
        let file = std::fs::OpenOptions::new().write(true).open(cache).unwrap();
        file.write_all_at(&commitment, at as u64).unwrap();
    }

    fn round1_rho(signers: &[Signer], leaf: u32, quorum: &[usize]) -> Digest {
        let parts: Vec<Digest> = quorum
            .iter()
            .map(|&j| signers[j].round1_share(leaf, quorum, &[1; ROUND1_CONTEXT_LEN]).unwrap())
            .collect();
        signers[0].combine_round1(leaf, quorum, &parts).unwrap()
    }

    #[test]
    fn a_commitment_changed_in_the_cache_after_the_open_admits_no_other_randomizer_after_eviction() {
        let dirs = dealt_shape(4, 3);
        let exported = exported(&dirs);
        let signers = exported_signers(&exported, "records", Mode::Provision).unwrap();
        let (leaf, root, quorum) = (3, [0x33; MESSAGE_LEN], [0, 1, 2]);
        let rho = round1_rho(&signers, leaf, &quorum);
        let first = signers[0].round2_shares(leaf, &root, &quorum, &rho).unwrap();
        // Another writer changes the commitment in place, and the cache of the searches is evicted.
        let other: Digest = [0xab; N];
        let public_key = signers[0].key().public_key();
        for (_, cache) in &exported {
            tamper_commitment(cache, &public_key, leaf, &other);
        }
        for signer in &signers {
            signer.grinds.0.lock().unwrap().clear();
        }
        // The commitment of the scan still decides: the other value is refused before any search or part.
        assert!(matches!(
            signers[0].check_rho_for_test(leaf, &other),
            Err(StepError::Failed(_))
        ));
        let refused = signers[0].round2_shares(leaf, &root, &quorum, &other);
        assert!(matches!(refused, Err(StepError::Failed(_))), "{refused:?}");
        let combiner = Combiner::open(&exported[3].0, &exported[3].1);
        assert!(combiner.is_err(), "a changed file no longer opens");
        // The true value gives the same part again.
        assert_eq!(signers[0].round2_shares(leaf, &root, &quorum, &rho).unwrap(), first);
    }

    #[test]
    fn a_retry_across_a_restart_gives_the_same_part_and_a_reopen_under_another_cache_is_refused() {
        let dirs = dealt_shape(4, 3);
        let exported = exported(&dirs);
        let (leaf, root, quorum) = (5, [0x55; MESSAGE_LEN], [0, 1, 3]);
        let (rho, first) = {
            let signers = exported_signers(&exported, "records", Mode::Provision).unwrap();
            let rho = round1_rho(&signers, leaf, &quorum);
            (rho, signers[0].round2_shares(leaf, &root, &quorum, &rho).unwrap())
        };
        let signers = exported_signers(&exported, "records", Mode::Resume).unwrap();
        assert_eq!(signers[0].round2_shares(leaf, &root, &quorum, &rho).unwrap(), first);
        let public_key = signers[0].key().public_key();
        drop(signers);
        // A cache changed in place while the signer was down no longer matches the keystore.
        let (keystore, cache) = &exported[0];
        let original = std::fs::read(cache).unwrap();
        let other: Digest = [0xcd; N];
        tamper_commitment(cache, &public_key, leaf, &other);
        let error = Signer::open(
            keystore,
            &PASSWORD,
            cache,
            &keystore.parent().unwrap().join("records"),
            Mode::Resume,
        )
        .err()
        .unwrap();
        assert!(error.contains("SHA-256"), "{error}");
        // A keystore edited to name the changed cache opens unpinned, but its records were kept under the pinned
        // cache: the guard refuses them in every mode.
        let sha256: [u8; 32] = <sha2::Sha256 as sha2::Digest>::digest(std::fs::read(cache).unwrap()).into();
        let mut json: serde_json::Value = serde_json::from_str(&std::fs::read_to_string(keystore).unwrap()).unwrap();
        json["cache"]["sha256"] = hex::encode(sha256).into();
        json["cache"].as_object_mut().unwrap().remove("hash_tree_root");
        let edited = keystore.with_file_name("edited.json");
        std::fs::write(&edited, resealed(json)).unwrap();
        for mode in [Mode::Resume, Mode::Recover] {
            let records = keystore.parent().unwrap().join("records");
            let error = Signer::open(&edited, &PASSWORD, cache, &records, mode).err().unwrap();
            assert!(error.contains("another cache"), "{error}");
        }
        std::fs::write(cache, original).unwrap();
        let signers = exported_signers(&exported, "records", Mode::Resume).unwrap();
        assert_eq!(signers[0].round2_shares(leaf, &root, &quorum, &rho).unwrap(), first);
    }

    /// The signers of `exported` without their caches, pinned to their keystores, opened in `mode`.
    fn proved_signers(exported: &[(PathBuf, PathBuf)], records: &str, mode: Mode) -> Result<Vec<Signer>, String> {
        exported
            .iter()
            .map(|(keystore, _)| {
                let records = keystore.parent().unwrap().join(records);
                Signer::open_proved(keystore, &PASSWORD, &records, &pin_of(keystore), mode)
            })
            .collect()
    }

    /// The files of a records directory with their bytes, by name.
    fn record_files(dir: &Path) -> Vec<(String, Vec<u8>)> {
        let mut files: Vec<(String, Vec<u8>)> = std::fs::read_dir(dir)
            .unwrap()
            .map(|entry| entry.unwrap())
            .map(|entry| {
                (
                    entry.file_name().into_string().unwrap(),
                    std::fs::read(entry.path()).unwrap(),
                )
            })
            .collect();
        files.sort();
        files
    }

    /// For every quorum of each operator and two leaves, a signer without the cache gives the round-1 and round-2 parts
    /// of a signer with it, once it holds the commitment from the combiner's proof, and the combiner verifies the
    /// signature of the proved parts.
    #[test]
    fn a_signer_without_the_cache_gives_the_parts_of_a_signer_with_it_for_every_quorum() {
        let dirs = dealt_shape(4, 3);
        let exported = exported(&dirs);
        let full = exported_signers(&exported, "full", Mode::Provision).unwrap();
        let proved = proved_signers(&exported, "proved", Mode::Provision).unwrap();
        let combiner = Combiner::open_pinned(&exported[0].0, &exported[0].1, &pin_of(&exported[0].0)).unwrap();
        assert!(proved.iter().all(Signer::proved) && !full.iter().any(Signer::proved));
        assert_eq!(proved[0].cache_root(), Some(combiner.cache_root()));
        assert_eq!(full[0].cache_root(), Some(combiner.cache_root()));
        let quorums: Vec<Vec<usize>> = (0..16u32)
            .filter(|set| set.count_ones() == 3)
            .map(|set| (0..4).filter(|j| set >> j & 1 == 1).collect())
            .collect();
        for (leaf, root) in [(2, [0x22; MESSAGE_LEN]), (7, [0x77; MESSAGE_LEN])] {
            let proof = combiner.commitment_proof(leaf).unwrap();
            assert_eq!(proof.len(), crate::cache::proof_size(8));
            for quorum in &quorums {
                let context = [quorum.len() as u8; ROUND1_CONTEXT_LEN];
                let parts: Vec<Digest> = quorum
                    .iter()
                    .map(|&j| {
                        let part = proved[j].round1_share(leaf, quorum, &context).unwrap();
                        assert_eq!(full[j].round1_share(leaf, quorum, &context).unwrap(), part);
                        part
                    })
                    .collect();
                let rho = combiner.combine_round1(leaf, quorum, &parts).unwrap();
                let mut shares = vec![];
                for &j in quorum {
                    proved[j].add_proof(leaf, &proof).unwrap();
                    let part = proved[j].round2_shares(leaf, &root, quorum, &rho).unwrap();
                    assert_eq!(full[j].round2_shares(leaf, &root, quorum, &rho).unwrap(), part);
                    shares.push(part);
                }
                let shares: Vec<&[u8]> = shares.iter().map(Vec::as_slice).collect();
                let signature = combiner.combine_round2(leaf, &root, quorum, &rho, &shares).unwrap();
                assert!(wots::verify(&combiner.public_key(), &root, &signature));
                // A signer without the cache does not combine round 2.
                let refused = proved[quorum[0]].combine_round2(leaf, &root, quorum, &rho, &shares);
                assert!(matches!(refused, Err(StepError::Refused(_))), "{refused:?}");
            }
        }
    }

    /// A signer without the cache: a withheld proof releases nothing and writes no record, a proof it did not ask for
    /// or a wrong one is refused and changes nothing, a valid one admits round 2, and a keystore or pin without the
    /// matching root does not open.
    #[test]
    fn check_rho_writes_nothing_and_asks_for_the_proof() {
        let dirs = dealt_shape(4, 3);
        let exported = exported(&dirs);
        let full = exported_signers(&exported, "full", Mode::Provision).unwrap();
        let proved = proved_signers(&exported, "proved", Mode::Provision).unwrap();
        let combiner = Combiner::open_pinned(&exported[0].0, &exported[0].1, &pin_of(&exported[0].0)).unwrap();
        let records = exported[0].0.parent().unwrap().join("proved");
        let (leaf, quorum) = (4, [0, 1, 2]);
        let before = record_files(&records);
        let rho = round1_rho(&full, leaf, &quorum);
        // A fresh signer (as after a restart) holds no commitment: check_rho asks for the proof, which it then takes.
        let proof = combiner.commitment_proof(leaf).unwrap();
        assert!(matches!(
            proved[0].check_rho(leaf, &rho),
            Err(StepError::NoCommitment(_))
        ));
        proved[0].add_proof(leaf, &proof).unwrap();
        proved[0].check_rho(leaf, &rho).unwrap();
        assert!(matches!(proved[0].check_rho(leaf, &[0; N]), Err(StepError::Failed(_))));
        full[0].check_rho(leaf, &rho).unwrap();
        assert_eq!(record_files(&records), before, "check_rho writes no record");
    }

    #[test]
    fn a_signer_without_the_cache_refuses_wrong_unsolicited_and_withheld_proofs() {
        let dirs = dealt_shape(4, 3);
        let exported = exported(&dirs);
        let full = exported_signers(&exported, "full", Mode::Provision).unwrap();
        let proved = proved_signers(&exported, "proved", Mode::Provision).unwrap();
        let combiner = Combiner::open_pinned(&exported[0].0, &exported[0].1, &pin_of(&exported[0].0)).unwrap();
        let records = exported[0].0.parent().unwrap().join("proved");
        let (leaf, root, quorum) = (4, [0x44; MESSAGE_LEN], [0, 1, 2]);
        let before = record_files(&records);
        // An unsolicited proof, even a valid one, is refused and changes nothing.
        let proof = combiner.commitment_proof(leaf).unwrap();
        assert!(matches!(proved[0].add_proof(leaf, &proof), Err(StepError::Refused(_))));
        let rho = round1_rho(&full, leaf, &quorum);
        let withheld = proved[0].round2_shares(leaf, &root, &quorum, &rho);
        assert!(matches!(withheld, Err(StepError::NoCommitment(_))), "{withheld:?}");
        assert_eq!(record_files(&records), before, "a withheld proof writes no record");
        // Now asked for: wrong proofs fail and leave everything as it was.
        let other_dirs = dealt_shape(4, 3);
        let other = crate::steps::tests::exported(&other_dirs);
        let other_combiner = Combiner::open(&other[0].0, &other[0].1).unwrap();
        let mut flipped = proof.clone();
        flipped[3] ^= 1;
        let wrong = [
            combiner.commitment_proof(leaf + 1).unwrap(),
            flipped,
            other_combiner.commitment_proof(leaf).unwrap(),
            proof[..proof.len() - 32].to_vec(),
            [&proof[..], &[0; 32]].concat(),
            vec![],
        ];
        for bad in &wrong {
            let error = proved[0].add_proof(leaf, bad);
            assert!(matches!(error, Err(StepError::Failed(_))), "{error:?}");
            let still = proved[0].round2_shares(leaf, &root, &quorum, &rho);
            assert!(matches!(still, Err(StepError::NoCommitment(_))), "{still:?}");
        }
        assert_eq!(record_files(&records), before, "a wrong proof writes no record");
        // A proof for a leaf with no key, and one for a leaf the guard closed, are refused.
        assert!(matches!(
            proved[0].add_proof(1 << 20, &proof),
            Err(StepError::Refused(_))
        ));
        // The valid one: a wrong rho still fails before the record, the right one signs.
        proved[0].add_proof(leaf, &proof).unwrap();
        let bad_rho = proved[0].round2_shares(leaf, &root, &quorum, &[0; N]);
        assert!(matches!(bad_rho, Err(StepError::Failed(_))), "{bad_rho:?}");
        assert_eq!(record_files(&records), before);
        let part = proved[0].round2_shares(leaf, &root, &quorum, &rho).unwrap();
        assert_eq!(part, full[0].round2_shares(leaf, &root, &quorum, &rho).unwrap());
        assert_ne!(record_files(&records), before);
        // A second proof of the same leaf keeps the same commitment; a signer with the cache takes no proof.
        proved[0].add_proof(leaf, &proof).unwrap();
        assert!(matches!(full[0].add_proof(leaf, &proof), Err(StepError::Refused(_))));
        // Raising the floor past a leaf closes it to proofs too.
        proved[0].round1_share(1, &quorum, &[0; ROUND1_CONTEXT_LEN]).unwrap();
        proved[0].guard().raise_floor(0, 2).unwrap();
        let closed = proved[0].add_proof(1, &combiner.commitment_proof(1).unwrap());
        assert!(matches!(closed, Err(StepError::Refused(_))), "{closed:?}");
        drop(proved);
        // A keystore without cache.hash_tree_root does not support proofs; a pin with another root is refused.
        let (keystore, _) = &exported[1];
        let mut json: serde_json::Value = serde_json::from_str(&std::fs::read_to_string(keystore).unwrap()).unwrap();
        json["cache"].as_object_mut().unwrap().remove("hash_tree_root");
        let rootless = keystore.with_file_name("rootless.json");
        std::fs::write(&rootless, resealed(json)).unwrap();
        let fresh = keystore.parent().unwrap().join("fresh");
        let error = Signer::open_proved(&rootless, &PASSWORD, &fresh, &pin_of(keystore), Mode::Provision).err();
        assert!(error.unwrap().contains("does not support commitment proofs"));
        let mut wrong = pin_of(keystore);
        wrong.cache_root[0] ^= 1;
        let error = Signer::open_proved(keystore, &PASSWORD, &fresh, &wrong, Mode::Provision).err();
        assert_eq!(
            error.unwrap(),
            "the keystore cache.hash_tree_root differs from the pinned one"
        );
        // A signer with the cache and a pin of another root: the keystore differs first, and with the keystore's
        // root removed the cache itself refuses to give the pinned root.
        let error = Signer::open_pinned(
            &rootless,
            &PASSWORD,
            &exported[1].1,
            &fresh,
            Some(&wrong),
            Mode::Provision,
        );
        assert!(error.err().unwrap().contains("SSZ root"));
        assert!(Combiner::open_pinned(&rootless, &exported[1].1, &wrong).is_err());
    }

    /// A signer without the cache retries round 2 across a restart with a fresh proof and gives the same part; a signer
    /// with the cache reopens the same records (the digests agree); a reopen under changed signer inputs (another
    /// layout) is refused in every mode.
    #[test]
    fn a_signer_without_the_cache_retries_across_a_restart_and_refuses_changed_inputs() {
        let dirs = dealt_shape(4, 3);
        let exported = exported(&dirs);
        let combiner = Combiner::open_pinned(&exported[0].0, &exported[0].1, &pin_of(&exported[0].0)).unwrap();
        let (leaf, root, quorum) = (6, [0x66; MESSAGE_LEN], [0, 1, 3]);
        let proof = combiner.commitment_proof(leaf).unwrap();
        let (rho, first) = {
            let signers = proved_signers(&exported, "records", Mode::Provision).unwrap();
            let parts: Vec<Digest> = quorum
                .iter()
                .map(|&j| {
                    signers[j]
                        .round1_share(leaf, &quorum, &[1; ROUND1_CONTEXT_LEN])
                        .unwrap()
                })
                .collect();
            let rho = combiner.combine_round1(leaf, &quorum, &parts).unwrap();
            signers[0].add_proof(leaf, &proof).unwrap();
            (rho, signers[0].round2_shares(leaf, &root, &quorum, &rho).unwrap())
        };
        let signers = proved_signers(&exported, "records", Mode::Resume).unwrap();
        let retry = signers[0].round2_shares(leaf, &root, &quorum, &rho);
        assert!(matches!(retry, Err(StepError::NoCommitment(_))), "{retry:?}");
        signers[0].add_proof(leaf, &proof).unwrap();
        assert_eq!(signers[0].round2_shares(leaf, &root, &quorum, &rho).unwrap(), first);
        // Another root at the used leaf is refused after the proof, as before the restart.
        let other = signers[0].round2_shares(leaf, &root.map(|b| b ^ 1), &quorum, &rho);
        assert!(matches!(other, Err(StepError::Refused(_))), "{other:?}");
        drop(signers);
        let full = exported_signers(&exported, "records", Mode::Resume).unwrap();
        assert_eq!(full[0].round2_shares(leaf, &root, &quorum, &rho).unwrap(), first);
        drop(full);
        // Another layout in the keystore changes the signer inputs: the records are foreign.
        let (keystore, _) = &exported[0];
        let mut json: serde_json::Value = serde_json::from_str(&std::fs::read_to_string(keystore).unwrap()).unwrap();
        json["layout"] = "gasper-v0".into();
        let edited = keystore.with_file_name("edited.json");
        std::fs::write(&edited, resealed(json)).unwrap();
        let records = keystore.parent().unwrap().join("records");
        for mode in [Mode::Resume, Mode::Recover] {
            let error = Signer::open_proved(&edited, &PASSWORD, &records, &pin_of(keystore), mode).err();
            assert!(error.unwrap().contains("another cache"), "{mode:?}");
        }
    }

    /// The signer-input digest changes with each of its inputs.
    #[test]
    fn the_signer_input_digest_covers_the_root_the_cache_the_leaves_the_layout_and_the_search() {
        use crate::keystore::CacheId;
        use crate::signer::signer_inputs_with;
        let id = CacheId {
            sha256: [1; 32],
            size: 100,
            hash_tree_root: None,
        };
        let ranges = Ranges::prefix(8).unwrap();
        let base = signer_inputs_with(&[2; 32], &id, &ranges, Some("orbit-v0"), 0);
        let variants = [
            signer_inputs_with(&[3; 32], &id, &ranges, Some("orbit-v0"), 0),
            signer_inputs_with(
                &[2; 32],
                &CacheId { sha256: [9; 32], ..id },
                &ranges,
                Some("orbit-v0"),
                0,
            ),
            signer_inputs_with(&[2; 32], &CacheId { size: 101, ..id }, &ranges, Some("orbit-v0"), 0),
            signer_inputs_with(&[2; 32], &id, &Ranges::prefix(9).unwrap(), Some("orbit-v0"), 0),
            signer_inputs_with(&[2; 32], &id, &ranges, None, 0),
            signer_inputs_with(&[2; 32], &id, &ranges, Some("orbit-v0"), 1),
        ];
        let distinct: std::collections::HashSet<[u8; 32]> = variants.iter().copied().chain([base]).collect();
        assert_eq!(distinct.len(), variants.len() + 1);
        // The keystore's own root field is not an input: the root passed is.
        let rooted = CacheId {
            hash_tree_root: Some([5; 32]),
            ..id
        };
        assert_eq!(
            signer_inputs_with(&[2; 32], &rooted, &ranges, Some("orbit-v0"), 0),
            base
        );
    }

    #[test]
    fn concurrent_first_calls_of_round_2_give_one_part() {
        let dirs = dealt_shape(4, 3);
        let exported = exported(&dirs);
        let signers = exported_signers(&exported, "records", Mode::Provision).unwrap();
        let (leaf, root, quorum) = (6, [0x66; MESSAGE_LEN], [0, 2, 3]);
        let rho = round1_rho(&signers, leaf, &quorum);
        let other_root = [0x67; MESSAGE_LEN];
        let parts: Vec<Result<Vec<u8>, StepError>> = thread::scope(|scope| {
            let calls: Vec<_> = (0..8)
                .map(|k| {
                    let signer = &signers[0];
                    let root = if k % 4 == 3 { other_root } else { root };
                    scope.spawn(move || {
                        signer
                            .round2_shares(leaf, &root, &quorum, &rho)
                            .map(|part| (root, part))
                    })
                })
                .collect();
            calls
                .into_iter()
                .map(|call| call.join().unwrap().map(|(root, part)| [&root[..], &part].concat()))
                .collect()
        });
        // One root wins the leaf; every call for it gets the same part, every call for the other is refused.
        let accepted: std::collections::HashSet<Vec<u8>> = parts.iter().filter_map(|part| part.clone().ok()).collect();
        assert_eq!(accepted.len(), 1, "{accepted:?}");
        let winner = accepted.into_iter().next().unwrap();
        for part in &parts {
            match part {
                Ok(part) => assert_eq!(part, &winner),
                Err(error) => assert!(matches!(error, StepError::Refused(_)), "{error}"),
            }
        }
    }

    /// The signers of a dealt 2-of-3 key of the 16 one-off leaves, whose keystore names orbit-v0, on `records`.
    fn one_off_signers(dirs: &[TempDir], records: &str, mode: Mode) -> Vec<Signer> {
        dirs.iter()
            .map(|dir| {
                let mut key = KeyShare::from_prawns(dir).unwrap();
                key.layout = Some(crate::layout::ORBIT_V0.into());
                Signer::new(key, &dir.join(records), mode).unwrap()
            })
            .collect()
    }

    /// The leaf of a signature, its first word, big-endian.
    fn signature_leaf(signature: &Signature) -> u32 {
        wots::signature_leaf(signature).unwrap()
    }

    /// The signature of the one-off `request` for `root` by `quorum`, with the warning of each operator.
    fn one_off_sign(
        signers: &[Signer],
        request: OneOffRequest,
        root: &Message,
        quorum: &[usize],
    ) -> Result<(Signature, Option<&'static str>), StepError> {
        let leaf = request.leaf()?;
        let rho = round1_rho(signers, leaf, quorum);
        let parts: Vec<OneOffShares> = quorum
            .iter()
            .map(|&j| signers[j].one_off_shares(request, root, quorum, &rho))
            .collect::<Result<_, _>>()?;
        assert!(
            parts
                .iter()
                .all(|part| part.leaf == leaf && part.warning == parts[0].warning)
        );
        let shares: Vec<&[u8]> = parts.iter().map(|part| part.shares.as_slice()).collect();
        let signature = signers[0].combine_round2(leaf, root, quorum, &rho, &shares)?;
        Ok((signature, parts[0].warning))
    }

    /// The proof of possession, the deposit proof and the exit sign at leaves 0, 1 and 2, and an identical re-sign of
    /// each, after a restart too, gives the same signature and no warning.
    #[test]
    fn one_offs_sign_at_fixed_leaves_and_an_identical_re_sign_is_idempotent() {
        let dirs = dealt_ranges(3, 2, &Ranges::prefix(16).unwrap());
        let quorum = [0, 1];
        let signers = one_off_signers(&dirs, "one-offs", Mode::Provision);
        let public_key = signers[0].key().public_key();
        let requests = [
            (OneOffRequest::ProofOfPossession, 0, [0x10; MESSAGE_LEN]),
            (OneOffRequest::DepositProof, 1, [0x11; MESSAGE_LEN]),
            (OneOffRequest::Exit, 2, [0x12; MESSAGE_LEN]),
        ];
        let mut signatures = Vec::new();
        for (request, leaf, root) in requests {
            assert_eq!(request.leaf(), Ok(leaf));
            let (signature, warning) = one_off_sign(&signers, request, &root, &quorum).unwrap();
            assert!(wots::verify(&public_key, &root, &signature));
            assert_eq!((signature_leaf(&signature), warning), (leaf, None));
            signatures.push(signature);
        }
        drop(signers);
        let again = one_off_signers(&dirs, "one-offs", Mode::Resume);
        for ((request, _, root), signature) in requests.into_iter().zip(signatures) {
            assert_eq!(one_off_sign(&again, request, &root, &[1, 2]), Ok((signature, None)));
        }
    }

    /// An EIP-8559 import of leaves 0 and 2 (proof of possession and exit, signed elsewhere) closes exactly those: the
    /// deposit proof at leaf 1 still signs a first configuration, while leaves 0 and 2 refuse any message in both
    /// rounds.
    #[test]
    fn an_import_of_the_proof_and_the_exit_leaves_the_deposit_proof_open() {
        let dirs = dealt_ranges(3, 2, &Ranges::prefix(16).unwrap());
        let quorum = [0, 1];
        let signers = one_off_signers(&dirs, "one-offs", Mode::Recover);
        let public_key = signers[0].key().public_key();
        let gvr = [0x4b; 32];
        let file = interchange::write(&public_key, &gvr, &[(0, 0), (2, 2)]);
        for signer in &signers {
            signer.import_8559(&gvr, &file).unwrap();
            signer.guard().raise_floor(0, 0).unwrap();
        }
        let binding = [0x11; MESSAGE_LEN];
        let (signature, warning) = one_off_sign(&signers, OneOffRequest::DepositProof, &binding, &quorum).unwrap();
        assert!(wots::verify(&public_key, &binding, &signature));
        assert_eq!((signature_leaf(&signature), warning), (DEPOSIT_PROOF_LEAF, None));
        for leaf in [POP_LEAF, layout::EXIT_LEAF] {
            let refused = signers[0].round1_share(leaf, &quorum, &[1; ROUND1_CONTEXT_LEN]);
            assert!(matches!(refused, Err(StepError::Refused(reason)) if reason.contains("imported")));
            for root in [[0; MESSAGE_LEN], [0x12; MESSAGE_LEN], crate::guard::IMPORTED_ROOT] {
                assert!(signers[0].guard().acquire(leaf, &root).is_err());
            }
        }
        // Restarted, the record still shows leaf 1's deposit proof and the imported leaves.
        drop(signers);
        let again = one_off_signers(&dirs, "one-offs", Mode::Resume);
        assert_eq!(
            one_off_sign(&again, OneOffRequest::DepositProof, &binding, &[1, 2]),
            Ok((signature, None))
        );
        assert!(
            again[0]
                .round1_share(layout::EXIT_LEAF, &quorum, &[1; ROUND1_CONTEXT_LEN])
                .is_err()
        );
        assert_eq!(
            interchange::read(&again[0].export_8559(&gvr), &public_key, &gvr)
                .unwrap()
                .ranges,
            vec![(0, 2)]
        );
    }

    /// A deposit proof of another configuration at leaf 1 is refused, by the one-off path and by the generic round 2,
    /// after a restart too; so is a second exit message: the exit is canonical.
    #[test]
    fn a_different_deposit_proof_or_exit_is_refused_once_its_leaf_is_used() {
        let dirs = dealt_ranges(3, 2, &Ranges::prefix(16).unwrap());
        let quorum = [0, 1];
        let signers = one_off_signers(&dirs, "one-offs", Mode::Provision);
        let (a, b) = ([0xa; MESSAGE_LEN], [0xb; MESSAGE_LEN]);
        let (exit, other_exit) = ([0xe; MESSAGE_LEN], [0xf; MESSAGE_LEN]);
        one_off_sign(&signers, OneOffRequest::DepositProof, &a, &quorum).unwrap();
        let (signature, _) = one_off_sign(&signers, OneOffRequest::Exit, &exit, &quorum).unwrap();
        drop(signers);
        let again = one_off_signers(&dirs, "one-offs", Mode::Resume);
        let refused = one_off_sign(&again, OneOffRequest::DepositProof, &b, &quorum);
        assert!(matches!(refused, Err(StepError::Refused(reason)) if reason.contains("another deposit proof")));
        let rho = round1_rho(&again, DEPOSIT_PROOF_LEAF, &quorum);
        let refused = Err(StepError::Refused("leaf 1 holds another root".into()));
        assert_eq!(again[0].round2_shares(DEPOSIT_PROOF_LEAF, &b, &quorum, &rho), refused);
        let refused = Err(StepError::Refused("leaf 2 holds another root".into()));
        assert_eq!(one_off_sign(&again, OneOffRequest::Exit, &other_exit, &quorum), refused);
        assert_eq!(
            one_off_sign(&again, OneOffRequest::Exit, &exit, &quorum),
            Ok((signature, None))
        );
    }

    /// A spare leaf signs only an explicit re-bind of a bound key: the generic round 2 refuses it for a layout key, a
    /// re-bind needs a deposit proof at leaf 1 that differs, signs at the leaf that the caller names with the warning,
    /// is kept across a restart and repeats idempotently. The top re-bind leaf, 15, leaves the exit leaf open.
    #[test]
    fn a_re_bind_signs_at_a_spare_leaf_only_behind_the_flag() {
        let dirs = dealt_ranges(3, 2, &Ranges::prefix(16).unwrap());
        let quorum = [0, 1];
        let signers = one_off_signers(&dirs, "one-offs", Mode::Provision);
        let (a, b, c) = ([0xa; MESSAGE_LEN], [0xb; MESSAGE_LEN], [0xc; MESSAGE_LEN]);
        let rebind = |spare| OneOffRequest::Rebind { spare };
        // Without the flag, a spare leaf is refused before any record.
        let rho = round1_rho(&signers, FIRST_SPARE_LEAF, &quorum);
        assert!(matches!(
            signers[0].round2_shares(FIRST_SPARE_LEAF, &b, &quorum, &rho),
            Err(StepError::Refused(reason)) if reason.contains("spare one-off leaf")
        ));
        // A re-bind of a key with no deposit proof is refused: it signs at leaf 1.
        assert!(matches!(
            one_off_sign(&signers, rebind(0), &b, &quorum),
            Err(StepError::Refused(reason)) if reason.contains("holds no deposit proof")
        ));
        one_off_sign(&signers, OneOffRequest::DepositProof, &a, &quorum).unwrap();
        // The deposit proof of leaf 1 again, and a spare past leaf 15, are refused.
        assert!(matches!(
            one_off_sign(&signers, rebind(0), &a, &quorum),
            Err(StepError::Refused(reason)) if reason.contains("holds this deposit proof")
        ));
        assert!(rebind(13).leaf().is_err());
        assert!(rebind(u32::MAX).leaf().is_err());
        // With the flag, the different configuration signs at the named spare leaf, with the warning.
        let (signature, warning) = one_off_sign(&signers, rebind(0), &b, &quorum).unwrap();
        assert_eq!(
            (signature_leaf(&signature), warning),
            (3, Some(crate::layout::REBIND_WARNING))
        );
        drop(signers);
        let again = one_off_signers(&dirs, "one-offs", Mode::Resume);
        assert_eq!(again[0].guard().state(3).unwrap().root(3), Some(b));
        assert_eq!(
            one_off_sign(&again, rebind(0), &b, &quorum),
            Ok((signature, Some(crate::layout::REBIND_WARNING)))
        );
        // The same proof at another spare is refused, another configuration at the used spare too.
        assert!(matches!(
            one_off_sign(&again, rebind(1), &b, &quorum),
            Err(StepError::Refused(reason)) if reason.contains("spare leaf 3 holds this deposit proof")
        ));
        let refused = Err(StepError::Refused("leaf 3 holds another root".into()));
        assert_eq!(one_off_sign(&again, rebind(0), &c, &quorum), refused);
        let (signature, _) = one_off_sign(&again, rebind(12), &c, &quorum).unwrap();
        assert_eq!(signature_leaf(&signature), 15);
        assert_eq!(again[0].guard().state(0).unwrap().base, 0);
        one_off_sign(&again, OneOffRequest::Exit, &[0xe; MESSAGE_LEN], &quorum).unwrap();
        // A key whose keystore names no layout has no spare gate.
        let plain_dirs = dealt_ranges(3, 2, &Ranges::prefix(16).unwrap());
        let plain = steps(&plain_dirs, "records");
        assert!(step_sign(&plain, FIRST_SPARE_LEAF, &b, &quorum).is_ok());
    }

    /// A keystore that names gasper-v0 gets the spare gate on every path: round 2 of the steps (up to the end of the
    /// gasper-v0 one-offs, 255) and the networked signer, which refuses before any acknowledgement.
    #[test]
    fn a_gasper_v0_keystore_refuses_spare_leaves_in_the_steps_and_the_networked_signer() {
        let dirs = dealt_ranges(3, 2, &Ranges::prefix(16).unwrap());
        let fast = crate::keystore::Kdf::Scrypt { log_n: 4, r: 8, p: 1 };
        let (keystore, cache) = (dirs[0].join("keystore.json"), dirs[0].join("cache.ssz"));
        crate::signer::export_layout(&dirs[0], &PASSWORD, fast, 1, Some("gasper-v0"), &keystore, &cache).unwrap();
        let signer = Signer::open(&keystore, &PASSWORD, &cache, &dirs[0].join("records"), Mode::Provision).unwrap();
        assert_eq!(signer.key().layout(), Some("gasper-v0"));
        for leaf in [3, 5, 64, 255] {
            assert!(matches!(
                signer.round2_shares(leaf, &[1; MESSAGE_LEN], &[0, 1], &[0; N]),
                Err(StepError::Refused(reason)) if reason.contains("spare one-off leaf")
            ));
        }
        assert!(signer.key().check_spare(2).is_ok() && signer.key().check_spare(256).is_ok());
        let key =
            KeyShare::from_keystore(&crate::keystore::Keystore::read(&keystore).unwrap(), &PASSWORD, &cache).unwrap();
        let network = net::memory(3).remove(0);
        let networked =
            ThresholdSigner::new(key, &dirs[0].join("net-records"), network, Duration::from_secs(5)).unwrap();
        assert!(matches!(
            networked.sign(5, [1; MESSAGE_LEN]),
            Err(crate::signer::SignError::Refused(reason)) if reason.contains("spare one-off leaf")
        ));
    }
}
