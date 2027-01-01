//! This module is the signing side that a validator client drives: the key share of one operator, from its `prawns`
//! directory or from a keystore and its public cache, and a signer that runs the sign flow of [`crate::node::serve`]
//! over any transport.
//!
//! - [`ThresholdSigner`] owns a small tokio runtime on its own threads. The caller needs no runtime: it submits a job
//!   and polls its [`Ticket`], or waits on it.
//! - The signer also answers the sessions that its peers announce, for as long as it lives.
//! - A signing runs the acknowledgements with all `n` operators, which end at `Q` matching ones, and then the 2 PRAWNS
//!   rounds with the quorum, and it verifies the signature with `lean_xmss::verify` before it returns it. One silent
//!   operator stops it only when `Q = n`.

use std::path::{Path, PathBuf};
use std::sync::{Arc, mpsc};
use std::time::Duration;

use tokio::runtime::{self, Runtime};
use tokio::time;
use zeroize::Zeroizing;

use sha2::{Digest as _, Sha256};

use crate::cache::{self, Cache, Proved};
use crate::keystore::{CacheId, Kdf, Keystore, Leaves, Origin, Public, Share, Vrf};
use crate::node::net::Network;
use crate::node::serve::{self, Server, Session};
use crate::node::store::{self, Tree};
use crate::prawns::{ChainRow, Group, Operator};
use crate::ranges::Ranges;
use crate::wots::{self, Digest, Message, PublicKey};

/// The public rows, commitments and Merkle nodes of the keys, which all operators hold alike.
pub(crate) enum PublicTree {
    /// The `prawns/tree` file of the DKG.
    File(Tree),
    /// The SSZ cache that a keystore names.
    Cache(Cache),
    /// No cache: the commitments whose proofs verified against the pinned `hash_tree_root`. It has no rows and no
    /// Merkle levels, so it signs but does not combine round 2.
    Proved(Proved),
}

/// The methods that take a leaf need one that the key covers, [`KeyShare::covers`].
impl PublicTree {
    pub(crate) fn ranges(&self) -> &Ranges {
        match self {
            PublicTree::File(tree) => &tree.ranges,
            PublicTree::Cache(cache) => &cache.ranges,
            PublicTree::Proved(proved) => &proved.ranges,
        }
    }

    /// Whether it holds the rows and the Merkle levels that combining round 2 needs.
    pub(crate) fn has_rows(&self) -> bool {
        !matches!(self, PublicTree::Proved(_))
    }

    /// The rows of a key; only a tree with rows ([`PublicTree::has_rows`]).
    pub(crate) fn cpk(&self, leaf: u32) -> Vec<ChainRow> {
        match self {
            PublicTree::File(tree) => tree.cpk(leaf),
            PublicTree::Cache(cache) => cache.cpk(leaf),
            PublicTree::Proved(_) => panic!("a signer without a cache has no rows"),
        }
    }

    /// The commitment `c_e` of `leaf`: from the authenticated scan, or, without a cache, from a verified proof if one
    /// was taken.
    pub(crate) fn commitment(&self, leaf: u32) -> Option<Digest> {
        match self {
            PublicTree::File(tree) => Some(tree.commitment(leaf)),
            PublicTree::Cache(cache) => Some(cache.commitment(leaf)),
            PublicTree::Proved(proved) => proved.commitment(leaf),
        }
    }

    /// The authentication path of a key; only a tree with rows ([`PublicTree::has_rows`]).
    pub(crate) fn path(&self, leaf: u32) -> Vec<u8> {
        match self {
            PublicTree::File(tree) => tree.path(leaf),
            PublicTree::Cache(cache) => cache.path(leaf),
            PublicTree::Proved(_) => panic!("a signer without a cache has no Merkle levels"),
        }
    }

    /// The SSZ `hash_tree_root` of the cache: computed by the open, or pinned. The files of the ceremony have none.
    pub(crate) fn cache_root(&self) -> Option<[u8; 32]> {
        match self {
            PublicTree::File(_) => None,
            PublicTree::Cache(cache) => Some(cache.hash_tree_root()),
            PublicTree::Proved(proved) => Some(proved.root()),
        }
    }
}

/// The domain of the signer-input digest, versioned.
const SIGNER_INPUTS: &[u8] = b"tlxmss-signer-inputs-v0";

/// The commitment scheme that a signer-input digest names: the SSZ `hash_tree_root` of the ERC's `Cache` with
/// commitment proofs of [`crate::cache::CommitmentProof`], version 0.
const PROOF_SCHEME: &[u8] = b"ssz-cache-commitment-v0";

/// The digest of the inputs that fix what a signer opens at a leaf, which a leaf guard pins across every reopen: the
/// commitment scheme and the cache's `hash_tree_root` (which fix every commitment), the cache's SHA-256 and size
/// (its identity), the leaves and the layout name, and the version of the randomizer search. A signer that reads the
/// cache and one that takes proofs give the same digest for the same key: both use the commitments of that root, so
/// their records are interchangeable.
pub(crate) fn signer_inputs(root: &[u8; 32], cache: &CacheId, ranges: &Ranges, layout: Option<&str>) -> [u8; 32] {
    signer_inputs_with(root, cache, ranges, layout, wots::GRIND_VERSION)
}

/// [`signer_inputs`] under the search version `grind`.
pub(crate) fn signer_inputs_with(
    root: &[u8; 32],
    cache: &CacheId,
    ranges: &Ranges,
    layout: Option<&str>,
    grind: u32,
) -> [u8; 32] {
    let mut hash = Sha256::new();
    let mut field = |bytes: &[u8]| {
        hash.update((bytes.len() as u32).to_le_bytes());
        hash.update(bytes);
    };
    field(SIGNER_INPUTS);
    field(PROOF_SCHEME);
    field(root);
    field(&cache.sha256);
    field(&cache.size.to_le_bytes());
    field(&ranges.bytes());
    field(layout.unwrap_or("").as_bytes());
    field(&grind.to_le_bytes());
    hash.finalize().into()
}

/// The signing setup of one operator: its secret share, the group public key and the public tree.
pub struct KeyShare {
    pub(crate) group: Group,
    pub(crate) operator: Operator,
    public_key: PublicKey,
    vrf_seed: Option<Zeroizing<[u8; 32]>>,
    pub(crate) tree: PublicTree,
    /// The digest that the leaf guard binds its records to: [`signer_inputs`] for a keystore, the commitments of the
    /// files of the ceremony for a `prawns` directory.
    pub(crate) inputs: [u8; 32],
    /// The name of the leaf layout of a keystore, if it names one.
    pub(crate) layout: Option<String>,
}

impl KeyShare {
    /// The key share in the `prawns` folder of `dir`, as the DKG writes it.
    pub fn from_prawns(dir: &Path) -> Result<KeyShare, String> {
        if !store::key_exists(dir) || !Operator::exists(dir) {
            return Err(format!("{} holds no key, run dkg first", dir.display()));
        }
        let (group, operator) = Operator::load(dir);
        let public_key: PublicKey = store::read_pk(dir)
            .try_into()
            .map_err(|_| "the public key is not 40 bytes")?;
        if wots::pk_parameter(&public_key) != operator.public_parameter {
            return Err("the public key and the key share have different P".into());
        }
        let tree = Tree::open(dir);
        Ok(KeyShare {
            group,
            operator,
            public_key,
            vrf_seed: store::try_read_vrf_seed(dir),
            inputs: tree.commitments_sha256(),
            tree: PublicTree::File(tree),
            layout: None,
        })
    }

    /// The key share of a keystore, with its cache, after the checks of the ERC's Loading section in its order:
    ///
    /// 1. the version and the scheme, before the KDF ([`Keystore::decrypt`]);
    /// 2. the decrypted share against the clear fields ([`Public::check_share`]);
    /// 3. the leaf ranges ([`crate::keystore::Leaves::ranges`]);
    /// 4. the cache: its size and SHA-256, the scheme, parameter set, ranges, `P` and root of its header, and the root
    ///    that its chain ends rebuild ([`Cache::open`], which reads it once);
    /// 5. the VRF root, recomputed from the VRF seed over `vrf.slots` ([`Public::check_vrf`]).
    ///
    /// It refuses a shape that the DKG of tlxmss does not support, and the keystore of a dealer: it expects a key
    /// ceremony's ([`KeyShare::from_keystore_expecting`] names the origin).
    pub fn from_keystore(keystore: &Keystore, password: &str, cache: &Path) -> Result<KeyShare, String> {
        KeyShare::from_keystore_rooted(keystore, password, cache, None, Origin::Ceremony)
    }

    /// [`KeyShare::from_keystore`] of a key of the origin `expected`: [`Origin::Dealer`] to import a dealer's key. Any
    /// other origin is refused before the KDF runs.
    pub fn from_keystore_expecting(
        keystore: &Keystore,
        password: &str,
        cache: &Path,
        expected: Origin,
    ) -> Result<KeyShare, String> {
        KeyShare::from_keystore_rooted(keystore, password, cache, None, expected)
    }

    /// [`KeyShare::from_keystore`], with the cache's `hash_tree_root` pinned from the signed lock, if any: the cache
    /// must give it, whatever the keystore says. The keystore must be of the origin `expected`.
    pub(crate) fn from_keystore_rooted(
        keystore: &Keystore,
        password: &str,
        cache: &Path,
        root: Option<[u8; 32]>,
        expected: Origin,
    ) -> Result<KeyShare, String> {
        keystore.check_version_scheme()?;
        let public = keystore.public()?;
        public.check_origin(expected)?;
        let share = keystore.decrypt(password)?;
        public.check_share(&share)?;
        let leaves = public.leaves.ranges()?;
        let id = CacheId {
            hash_tree_root: root.or(public.cache.hash_tree_root),
            ..public.cache
        };
        let cache = Cache::open(cache, &public.pubkey, &id, &leaves)?;
        public.check_vrf(&share)?;
        let (group, operator) = share.operator()?;
        Ok(KeyShare {
            group,
            operator,
            public_key: public.pubkey,
            vrf_seed: share.vrf_seed.map(Zeroizing::new),
            inputs: signer_inputs(
                &cache.hash_tree_root(),
                &public.cache,
                &leaves,
                public.layout.as_deref(),
            ),
            tree: PublicTree::Cache(cache),
            layout: public.layout.clone(),
        })
    }

    /// The key share of a keystore without its cache, for a signer that takes each commitment with a proof against
    /// `root`, the cache's `hash_tree_root` pinned from the operator-signed lock. It runs the ERC's Loading but for the
    /// cache (steps 1 to 3 and the VRF root), and in place of the cache check it requires the keystore's
    /// `cache.hash_tree_root` to be `root`: a keystore without it does not support proofs. That the cache of that root
    /// holds the rows and the commitments of this key is what the ceremony's full check showed; a proof shows only that
    /// a commitment is in it.
    pub(crate) fn from_keystore_proved(
        keystore: &Keystore,
        password: &str,
        root: [u8; 32],
        expected: Origin,
    ) -> Result<KeyShare, String> {
        keystore.check_version_scheme()?;
        let public = keystore.public()?;
        public.check_origin(expected)?;
        match public.cache.hash_tree_root {
            None => {
                return Err(
                    "the keystore has no cache.hash_tree_root, so this key does not support commitment proofs: \
                     open it with its cache"
                        .into(),
                );
            }
            Some(held) if held != root => {
                return Err("the keystore cache.hash_tree_root differs from the pinned one".into());
            }
            Some(_) => {}
        }
        let share = keystore.decrypt(password)?;
        public.check_share(&share)?;
        let leaves = public.leaves.ranges()?;
        public.check_vrf(&share)?;
        let (group, operator) = share.operator()?;
        Ok(KeyShare {
            group,
            operator,
            public_key: public.pubkey,
            vrf_seed: share.vrf_seed.map(Zeroizing::new),
            inputs: signer_inputs(&root, &public.cache, &leaves, public.layout.as_deref()),
            tree: PublicTree::Proved(Proved::new(&public.pubkey, leaves, root)),
            layout: public.layout.clone(),
        })
    }

    /// The group public key `P || root`, which `lean_xmss::verify` takes.
    pub fn public_key(&self) -> PublicKey {
        self.public_key
    }

    /// The operator number, its rank among the operators.
    pub fn id(&self) -> usize {
        self.operator.id
    }

    pub fn layout(&self) -> Option<&str> {
        self.layout.as_deref()
    }

    pub fn threshold(&self) -> usize {
        self.group.t
    }

    pub fn operators(&self) -> usize {
        self.group.n
    }

    /// The count of keys of the tree, the leaves of [`KeyShare::ranges`].
    pub fn leaves(&self) -> usize {
        self.tree.ranges().count() as usize
    }

    /// The leaves that can sign.
    pub fn ranges(&self) -> &Ranges {
        self.tree.ranges()
    }

    /// Whether the key has a one-time key at `leaf`. Every other leaf of the tree is a public surrogate, which cannot
    /// sign.
    pub fn covers(&self, leaf: u32) -> bool {
        self.tree.ranges().contains(leaf)
    }

    /// Refuses a spare one-off leaf (3 up to the end of the one-off region) of a key whose keystore names a layout:
    /// only an explicit re-bind of the deposit proof signs there ([`crate::steps::Signer::one_off_shares`]). The
    /// steps, the C ABI and the networked signer all check it.
    pub fn check_spare(&self, leaf: u32) -> Result<(), String> {
        let end = self.layout().and_then(crate::layout::one_off_end_of);
        match end.is_some_and(|end| (crate::layout::FIRST_SPARE_LEAF..end).contains(&leaf)) {
            true => Err(format!(
                "leaf {leaf} is a spare one-off leaf: only an explicit re-bind of the deposit proof signs there"
            )),
            false => Ok(()),
        }
    }

    /// The VRF seed that all operators know, if the key has one.
    pub fn vrf_seed(&self) -> Option<&[u8; 32]> {
        self.vrf_seed.as_deref()
    }
}

/// Writes the keystore of the key share in the `prawns` folder of `dir` for the chain `chain_id` to `keystore`, and its
/// cache to `cache`. Both files must be new.
pub fn export(
    dir: &Path,
    password: &str,
    kdf: Kdf,
    chain_id: u32,
    keystore: &Path,
    cache: &Path,
) -> Result<Keystore, String> {
    export_layout(dir, password, kdf, chain_id, None, keystore, cache)
}

/// [`export`], with the name and version of the leaf layout the key was made for, if known, as the keystore's
/// `layout`.
pub fn export_layout(
    dir: &Path,
    password: &str,
    kdf: Kdf,
    chain_id: u32,
    layout: Option<&str>,
    keystore: &Path,
    cache: &Path,
) -> Result<Keystore, String> {
    let (public, share) = export_parts(dir, chain_id, layout, cache)?;
    let written = Keystore::new(&share, &public, password, kdf);
    written.write(keystore)?;
    Ok(written)
}

/// The clear fields and the share of the key in the `prawns` folder of `dir`, after it writes the cache to the new file
/// `cache`.
pub(crate) fn export_parts(
    dir: &Path,
    chain_id: u32,
    layout: Option<&str>,
    cache: &Path,
) -> Result<(Public, Share), String> {
    let key = KeyShare::from_prawns(dir)?;
    let PublicTree::File(tree) = &key.tree else {
        unreachable!("a key from a directory has its tree file")
    };
    let vrf = store::read_vrf_root(dir)
        .filter(|&(slots, _)| slots > 0)
        .map(|(slots, root)| Vrf {
            root,
            slots: (0, slots - 1),
        });
    let parts = ShareParts {
        group: &key.group,
        operator: &key.operator,
        public_key: key.public_key,
        tree,
        // A ceremony without a VRF tree still derives a VRF seed; the share holds it only when the key has the tree.
        vrf: vrf.zip(key.vrf_seed.as_deref()),
        chain_id,
        layout,
        origin: Origin::Ceremony,
    };
    export_share(&parts, cache)
}

/// What an export writes of a key share, wherever the share comes from: the files of a ceremony or a dealer's memory.
pub(crate) struct ShareParts<'a> {
    pub group: &'a Group,
    pub operator: &'a Operator,
    pub public_key: PublicKey,
    /// The public tree of the key, as the ceremony stages it.
    pub tree: &'a Tree,
    /// The VRF tree and its seed, if the key has one.
    pub vrf: Option<(Vrf, &'a [u8; 32])>,
    /// The chain the key is for, the keystore's `chain_id`.
    pub chain_id: u32,
    pub layout: Option<&'a str>,
    pub origin: Origin,
}

/// The clear fields and the share of `parts`, after it writes the cache to the new file `cache`. The DKG's export and
/// the dealer both write through it, so their keystores and caches differ only in the values of the key.
pub(crate) fn export_share(parts: &ShareParts, cache: &Path) -> Result<(Public, Share), String> {
    let cache = cache::export(parts.tree, &parts.public_key, cache)?;
    let public = Public {
        pubkey: parts.public_key,
        chain_id: parts.chain_id,
        threshold: parts.group.t as u32,
        operators: parts.group.n as u32,
        index: parts.operator.id as u32,
        leaves: Leaves::of(&parts.tree.ranges),
        layout: parts.layout.map(str::to_string),
        vrf: parts.vrf.map(|(vrf, _)| vrf),
        cache,
        origin: parts.origin,
    };
    let share = Share::of(parts.group, parts.operator, parts.vrf.map(|(_, seed)| seed));
    // The writer holds itself to the loader's checks of the share against the clear fields.
    public.check_share(&share)?;
    Ok((public, share))
}

/// A leanXMSS signature of `lean_xmss::SIG_SIZE` bytes.
pub type Signature = [u8; lean_xmss::SIG_SIZE];

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum SignError {
    /// A request that this operator refuses: a leaf with no key, a quorum without this operator, or a leaf at which it
    /// acknowledged another root. A retry cannot help.
    Refused(String),
    /// The signing did not end in time, as when an operator is silent. A retry can help, with another quorum if the
    /// silent operator is in it.
    Timeout,
    /// The signing failed: too few acknowledgements, an operator that aborts or sends a bad part.
    Failed(String),
}

impl std::fmt::Display for SignError {
    fn fmt(&self, f: &mut std::fmt::Formatter) -> std::fmt::Result {
        match self {
            SignError::Refused(reason) => write!(f, "refused: {reason}"),
            SignError::Timeout => write!(f, "the signing timed out"),
            SignError::Failed(reason) => write!(f, "failed: {reason}"),
        }
    }
}

impl std::error::Error for SignError {}

/// The outcome of a submitted signing.
pub struct Ticket {
    receiver: mpsc::Receiver<Result<Signature, SignError>>,
}

impl Ticket {
    fn ready(outcome: Result<Signature, SignError>) -> Ticket {
        let (sender, receiver) = mpsc::sync_channel(1);
        sender.send(outcome).unwrap();
        Ticket { receiver }
    }

    /// The outcome once it is there, else none. It gives the outcome once.
    pub fn poll(&self) -> Option<Result<Signature, SignError>> {
        match self.receiver.try_recv() {
            Ok(outcome) => Some(outcome),
            Err(mpsc::TryRecvError::Empty) => None,
            Err(mpsc::TryRecvError::Disconnected) => Some(Err(SignError::Failed("the signer stopped".into()))),
        }
    }

    /// Blocks until the outcome is there.
    pub fn wait(self) -> Result<Signature, SignError> {
        let stopped = |_| SignError::Failed("the signer stopped".into());
        self.receiver.recv().map_err(stopped)?
    }
}

/// The threshold signer of one operator: it signs with a quorum of its peers, and answers their sessions.
pub struct ThresholdSigner {
    server: Arc<Server>,
    runtime: Option<Runtime>,
}

impl ThresholdSigner {
    /// A signer of `key` over `network`, with its records of acknowledgements and certificates in `records`, the
    /// leaf records that keep it from signing two roots at a leaf. A signing that takes longer than `timeout` fails.
    ///
    /// A network serves one signer at a time; a signer that a client drops and builds again on the same network takes
    /// over the sessions of its peers.
    pub fn new(key: KeyShare, records: &Path, network: Arc<Network>, timeout: Duration) -> Result<Self, String> {
        ThresholdSigner::with_ack_quorum(key, records, network, timeout, None)
    }

    /// As [`ThresholdSigner::new`], with the acknowledgement quorum `ack_quorum` in place of the default `⌊(n + t −
    /// 1)/2⌋ + 1`. [`serve::ack_quorum`] checks it; a quorum below the forgery bound `t − 1` logs a warning.
    pub fn with_ack_quorum(
        key: KeyShare,
        records: &Path,
        network: Arc<Network>,
        timeout: Duration,
        ack_quorum: Option<usize>,
    ) -> Result<Self, String> {
        if (key.id(), key.operators()) != (network.id, network.n) {
            return Err(format!(
                "the key is of operator {} of {}, the network of operator {} of {}",
                key.id(),
                key.operators(),
                network.id,
                network.n
            ));
        }
        serve::check_ack_quorum(key.operators(), key.threshold(), ack_quorum)?;
        serve::create_records(records).map_err(|error| format!("{}: {error}", records.display()))?;
        let runtime = runtime::Builder::new_multi_thread()
            .worker_threads(2)
            .thread_name("tlxmss-signer")
            .enable_all()
            .build()
            .map_err(|error| error.to_string())?;
        let server = Arc::new(Server::new(
            network,
            Some(key),
            PathBuf::from(records),
            None,
            timeout,
            ack_quorum,
        ));
        let _entered = runtime.enter();
        serve::listen(&server);
        Ok(ThresholdSigner {
            server,
            runtime: Some(runtime),
        })
    }

    pub fn public_key(&self) -> PublicKey {
        self.server.key().unwrap().public_key()
    }

    pub fn id(&self) -> usize {
        self.server.id
    }

    /// Signs the 40-byte `root` at `leaf` with the default quorum: this operator and the next `t - 1` operators that
    /// acknowledge the root, so a silent operator outside the first `Q` costs no time.
    pub fn submit(&self, leaf: u32, root: Message) -> Ticket {
        self.submit_with_quorum(leaf, root, &[])
    }

    /// Signs the 40-byte `root` at `leaf` with `quorum`, `t` operators that include this one. It refuses at once a
    /// request that it cannot sign, and else runs the signing on the threads of the signer.
    pub fn submit_with_quorum(&self, leaf: u32, root: Message, quorum: &[usize]) -> Ticket {
        let request = Session::Sign {
            leaf,
            quorum: quorum.to_vec(),
            message: root.to_vec(),
        };
        let session = match self.server.session(&request) {
            Ok(session) => session,
            Err(reason) => return Ticket::ready(Err(SignError::Refused(reason))),
        };
        if serve::acknowledged_other(&self.server.records, leaf, &root) {
            let reason = format!("leaf {leaf} holds the acknowledgement of another root");
            return Ticket::ready(Err(SignError::Refused(reason)));
        }
        let (sender, receiver) = mpsc::sync_channel(1);
        let server = self.server.clone();
        let runtime = self.runtime.as_ref().unwrap();
        runtime.spawn(async move {
            // The signing runs in a task of its own, so a panic in it becomes an error. A timeout drops the task, and
            // its channels send their aborts to the peers.
            let mut job = tokio::spawn({
                let server = server.clone();
                async move { server.flow(&session).await }
            });
            let outcome = match time::timeout(server.timeout, &mut job).await {
                Err(_) => {
                    job.abort();
                    Err(SignError::Timeout)
                }
                Ok(Err(error)) => Err(SignError::Failed(format!("the signing panics: {error}"))),
                Ok(Ok(Err(reason))) if reason.contains("holds another message") => Err(SignError::Refused(reason)),
                Ok(Ok(Err(reason))) => Err(SignError::Failed(reason)),
                Ok(Ok(Ok(signature))) => signature
                    .try_into()
                    .map_err(|_| SignError::Failed("the signature has another size".into())),
            };
            sender.send(outcome).ok();
        });
        Ticket { receiver }
    }

    /// Signs and blocks until the outcome is there.
    pub fn sign(&self, leaf: u32, root: Message) -> Result<Signature, SignError> {
        self.submit(leaf, root).wait()
    }
}

impl Drop for ThresholdSigner {
    /// Stops the tasks of the signer, so a new signer can take over its network.
    fn drop(&mut self) {
        if let Some(runtime) = self.runtime.take() {
            runtime.shutdown_timeout(Duration::from_secs(5));
        }
    }
}

#[cfg(test)]
mod tests {
    use std::thread;
    use std::time::Instant;

    use rand::SeedableRng;
    use rand::rngs::StdRng;
    use tokio::runtime::Runtime;

    use crate::dealer;
    use crate::dkg::{self, tests::settings};
    use crate::keystore::{LeafRange, Leaves};
    use crate::node::net;
    use crate::node::store::tests::{TempDir, temp_dirs};
    use crate::signer::*;

    static PASSWORD: std::sync::LazyLock<String> =
        std::sync::LazyLock::new(|| crate::test_passwords::password("default"));
    const FAST: Kdf = Kdf::Scrypt { log_n: 4, r: 8, p: 1 };
    /// Long, as for the other tests: an unoptimized signing grinds its randomizer for seconds, and longer beside the
    /// ceremonies of the other tests.
    const TIMEOUT: Duration = Duration::from_secs(600);

    /// A DKG of 8 keys with 64 VRF slots at `t`-of-`(2t - 1)`, over the in-memory transport. It returns the public key.
    fn dkg(t: usize, dirs: &[TempDir]) -> PublicKey {
        dkg_shape(2 * t - 1, None, &Ranges::prefix(8).unwrap(), dirs)
    }

    /// A DKG of the leaves `ranges` with 64 VRF slots at `n` operators with the threshold `threshold` of the request.
    fn dkg_shape(n: usize, threshold: Option<usize>, ranges: &Ranges, dirs: &[TempDir]) -> PublicKey {
        let networks = net::memory(n);
        let keys: Vec<Vec<u8>> = thread::scope(|s| {
            let handles: Vec<_> = networks
                .into_iter()
                .map(|network| {
                    s.spawn(move || {
                        let dir = &dirs[network.id];
                        let keygen = (dir.to_path_buf(), settings(dkg::BATCH_SIZE));
                        let server = Server::new(network, None, dir.to_path_buf(), Some(keygen), TIMEOUT, None);
                        let keygen = Session::Keygen {
                            ranges: ranges.clone(),
                            vrf_slots: 64,
                            threshold,
                        };
                        Runtime::new().unwrap().block_on(server.run(1, &keygen)).unwrap()
                    })
                })
                .collect();
            handles.into_iter().map(|h| h.join().unwrap()).collect()
        });
        assert!(keys.iter().all(|key| *key == keys[0]));
        keys[0][..wots::PUB_KEY_SIZE].try_into().unwrap()
    }

    /// Exports the key share of each directory to `keystore.json` and `cache.ssz` beside it, and loads it back.
    fn export_and_load(dirs: &[TempDir]) -> Vec<KeyShare> {
        dirs.iter()
            .map(|dir| {
                let (keystore, cache) = (dir.join("keystore.json"), dir.join("cache.ssz"));
                let written = export(dir, &PASSWORD, FAST, 1, &keystore, &cache).unwrap();
                let read = Keystore::read(&keystore).unwrap();
                assert_eq!(read, written);
                assert_eq!(
                    read.vrf.as_ref().map(|vrf| vrf.slots),
                    Some(LeafRange { first: 0, last: 63 })
                );
                KeyShare::from_keystore(&read, &PASSWORD, &cache).unwrap()
            })
            .collect()
    }

    /// Signers on fresh in-memory networks, with their records in `records` under each directory.
    fn signers(keys: Vec<KeyShare>, dirs: &[TempDir], timeout: Duration) -> Vec<ThresholdSigner> {
        keys.into_iter()
            .zip(net::memory(dirs.len()))
            .zip(dirs)
            .map(|((key, network), dir)| ThresholdSigner::new(key, &dir.join("records"), network, timeout).unwrap())
            .collect()
    }

    fn verifies(public_key: &PublicKey, root: &Message, signature: &Signature) -> bool {
        let public_key = lean_xmss::LeanXmssPublicKey::from_bytes(public_key);
        lean_xmss::verify(&public_key, root, &lean_xmss::LeanXmssSignature::from_bytes(signature))
    }

    #[test]
    fn after_a_dkg_at_2_of_3_and_an_export_each_quorum_signs_at_leaves_0_1_and_7_from_the_keystores() {
        let dirs = temp_dirs(3);
        let public_key = dkg(2, &dirs);
        let keys = export_and_load(&dirs);
        assert!(
            keys.iter()
                .all(|key| key.public_key() == public_key && key.leaves() == 8)
        );
        let signers = signers(keys, &dirs, TIMEOUT);
        for leaf in [0, 1, 7] {
            let root = [leaf as u8 + 1; wots::MESSAGE_LEN];
            let signatures: Vec<Signature> = [[0, 1], [0, 2], [1, 2]]
                .iter()
                .map(|quorum| {
                    let signer = &signers[quorum[0]];
                    let signature = signer.submit_with_quorum(leaf, root, quorum).wait().unwrap();
                    assert_eq!(crate::wots::signature_leaf(&signature), Some(leaf));
                    assert!(verifies(&public_key, &root, &signature));
                    assert!(!verifies(&public_key, &[0; wots::MESSAGE_LEN], &signature));
                    signature
                })
                .collect();
            // The randomizer and the opened values follow from the key, the leaf and the root, so all quorums give
            // one signature.
            assert!(signatures.iter().all(|signature| *signature == signatures[0]));
        }
    }

    /// A DKG of three ranges of 8 leaves at `n` operators and threshold `t`, an export and a reload of each share from
    /// its keystore and cache: the quorums sign at a leaf of each range, and a leaf in a gap or past the ranges is
    /// refused.
    fn a_dkg_of_several_ranges_signs_in_each_range_and_refuses_the_gaps(n: usize, t: usize, quorums: &[&[usize]]) {
        let ranges = crate::cache::tests::three_ranges();
        let dirs = temp_dirs(n);
        let threshold = (n != 2 * t - 1).then_some(t);
        let public_key = dkg_shape(n, threshold, &ranges, &dirs);
        let keys = export_and_load(&dirs);
        for (key, dir) in keys.iter().zip(&dirs) {
            assert_eq!(
                (key.public_key(), key.ranges(), key.leaves()),
                (public_key, &ranges, 24)
            );
            let keystore = Keystore::read(&dir.join("keystore.json")).unwrap();
            assert_eq!(keystore.leaves.ranges().unwrap(), ranges);
        }
        let signers = signers(keys, &dirs, TIMEOUT);
        let leaves = [3, (1 << 24) + 107, 1 << 30];
        for (leaf, quorum) in leaves.into_iter().zip(quorums.iter().cycle()) {
            let root = [leaf as u8 ^ 0x77; wots::MESSAGE_LEN];
            let signature = signers[quorum[0]]
                .submit_with_quorum(leaf, root, quorum)
                .wait()
                .unwrap();
            assert_eq!(crate::wots::signature_leaf(&signature), Some(leaf));
            assert!(verifies(&public_key, &root, &signature));
            assert!(!verifies(&public_key, &[0; wots::MESSAGE_LEN], &signature));
        }
        for gap in [
            8,
            (1 << 24) + 99,
            (1 << 24) + 108,
            (1 << 30) - 1,
            (1 << 30) + 8,
            u32::MAX,
        ] {
            let refused = signers[0].sign(gap, [1; wots::MESSAGE_LEN]).unwrap_err();
            assert_eq!(refused, SignError::Refused(format!("leaf {gap} has no key")));
        }
    }

    #[test]
    fn a_dkg_of_several_ranges_at_2_of_3_signs_in_each_range_and_refuses_the_gaps() {
        a_dkg_of_several_ranges_signs_in_each_range_and_refuses_the_gaps(3, 2, &[&[0, 1], &[1, 2], &[0, 2]]);
    }

    #[test]
    fn a_dkg_of_several_ranges_at_3_of_4_signs_in_each_range_and_refuses_the_gaps() {
        a_dkg_of_several_ranges_signs_in_each_range_and_refuses_the_gaps(4, 3, &[&[0, 1, 2], &[1, 2, 3], &[0, 2, 3]]);
    }

    #[test]
    fn a_dkg_at_3_of_5_exports_and_signs_with_two_quorums() {
        let dirs = temp_dirs(5);
        let public_key = dkg(3, &dirs);
        let signers = signers(export_and_load(&dirs), &dirs, TIMEOUT);
        let signature = signers[4].sign(2, [5; wots::MESSAGE_LEN]).unwrap();
        assert!(verifies(&public_key, &[5; wots::MESSAGE_LEN], &signature));
        let signature = signers[1]
            .submit_with_quorum(3, [6; wots::MESSAGE_LEN], &[1, 3, 4])
            .wait()
            .unwrap();
        assert!(verifies(&public_key, &[6; wots::MESSAGE_LEN], &signature));
    }

    #[test]
    fn after_a_dkg_at_3_of_4_and_an_export_each_of_the_four_quorums_signs_at_several_leaves_with_one_signature() {
        let dirs = temp_dirs(4);
        let public_key = dkg_shape(4, Some(3), &Ranges::prefix(16).unwrap(), &dirs);
        for (id, dir) in dirs.iter().enumerate() {
            let key = KeyShare::from_prawns(dir).unwrap();
            assert_eq!(
                (key.id(), key.threshold(), key.operators(), key.leaves()),
                (id, 3, 4, 16)
            );
            assert!(!dir.join("prawns/mpc_keys").exists());
        }
        let keys = export_and_load(&dirs);
        for (id, (key, dir)) in keys.iter().zip(&dirs).enumerate() {
            assert_eq!((key.id(), key.threshold(), key.operators()), (id, 3, 4));
            let keystore = Keystore::read(&dir.join("keystore.json")).unwrap();
            assert_eq!(
                (keystore.threshold, keystore.operators, keystore.index),
                (3, 4, id as u32)
            );
            // The secret is the SSZ share of 3 term seeds, 4 pair keys and the VRF seed: no MPC key.
            let share = keystore.decrypt(&PASSWORD).unwrap();
            let counts = (share.term_seeds.len(), share.pair_keys.len(), share.vrf_seed.is_some());
            assert_eq!((counts, share.bytes().len()), ((3, 4, true), 35 + 32 * (3 + 4 + 1)));
        }
        let signers = signers(keys, &dirs, TIMEOUT);
        let quorums: Vec<Vec<usize>> = (0..4).map(|out| (0..4).filter(|&i| i != out).collect()).collect();
        for leaf in [0, 5, 9, 15] {
            let root = [leaf as u8 + 1; wots::MESSAGE_LEN];
            let signatures: Vec<Signature> = quorums
                .iter()
                .map(|quorum| {
                    let signer = &signers[quorum[0]];
                    let signature = signer.submit_with_quorum(leaf, root, quorum).wait().unwrap();
                    assert_eq!(crate::wots::signature_leaf(&signature), Some(leaf));
                    assert!(verifies(&public_key, &root, &signature));
                    assert!(!verifies(&public_key, &[0; wots::MESSAGE_LEN], &signature));
                    signature
                })
                .collect();
            assert!(
                signatures.iter().all(|signature| *signature == signatures[0]),
                "leaf {leaf}"
            );
        }
    }

    /// A DKG of 8 leaves at `t`-of-`n`, then an export: every `t`-quorum signs two leaves, each with one signature
    /// that the upstream verifier accepts, and each share holds `C(n - 1, t - 1)` term seeds and no MPC key.
    fn a_dkg_exports_and_every_quorum_signs(n: usize, t: usize) {
        let dirs = temp_dirs(n);
        let public_key = dkg_shape(n, Some(t), &Ranges::prefix(8).unwrap(), &dirs);
        let keys = export_and_load(&dirs);
        let terms = (0..1u32 << (n - 1))
            .filter(|set| set.count_ones() as usize == t - 1)
            .count();
        for (id, (key, dir)) in keys.iter().zip(&dirs).enumerate() {
            assert_eq!((key.id(), key.threshold(), key.operators()), (id, t, n));
            assert!(!dir.join("prawns/mpc_keys").exists());
            let share = Keystore::read(&dir.join("keystore.json"))
                .unwrap()
                .decrypt(&PASSWORD)
                .unwrap();
            assert_eq!((share.term_seeds.len(), share.pair_keys.len()), (terms, n));
        }
        let signers = signers(keys, &dirs, TIMEOUT);
        let quorums: Vec<Vec<usize>> = (0..1u32 << n)
            .filter(|set| set.count_ones() as usize == t)
            .map(|set| (0..n).filter(|&i| set >> i & 1 == 1).collect())
            .collect();
        for leaf in [1, 6] {
            let root = [leaf as u8 + 0x40; wots::MESSAGE_LEN];
            let signatures: Vec<Signature> = quorums
                .iter()
                .map(|quorum| {
                    let signature = signers[quorum[0]]
                        .submit_with_quorum(leaf, root, quorum)
                        .wait()
                        .unwrap();
                    assert!(verifies(&public_key, &root, &signature), "{t}-of-{n} {quorum:?}");
                    signature
                })
                .collect();
            assert!(
                signatures.iter().all(|signature| *signature == signatures[0]),
                "{t}-of-{n} leaf {leaf}"
            );
        }
    }

    #[test]
    fn after_a_dkg_at_4_of_6_every_one_of_the_15_quorums_signs() {
        a_dkg_exports_and_every_quorum_signs(6, 4);
    }

    #[test]
    fn after_a_dkg_at_4_of_7_every_one_of_the_35_quorums_signs() {
        a_dkg_exports_and_every_quorum_signs(7, 4);
    }

    #[test]
    fn after_a_dkg_at_5_of_7_every_one_of_the_21_quorums_signs() {
        a_dkg_exports_and_every_quorum_signs(7, 5);
    }

    /// Dealt key shares of 8 keys at 2-of-3, from their directories.
    fn dealt(dirs: &[TempDir]) -> Vec<KeyShare> {
        dealer::keygen(dirs, 8, &mut StdRng::from_os_rng());
        dirs.iter().map(|dir| KeyShare::from_prawns(dir).unwrap()).collect()
    }

    #[test]
    fn a_signer_that_restarts_refuses_another_root_at_a_signed_leaf() {
        let dirs = temp_dirs(3);
        let networks = net::memory(3);
        let public_key = dealt(&dirs)[0].public_key();
        let signer = |id: usize| {
            let (key, records) = (KeyShare::from_prawns(&dirs[id]).unwrap(), dirs[id].join("records"));
            ThresholdSigner::new(key, &records, networks[id].clone(), TIMEOUT).unwrap()
        };
        let peers = [signer(1), signer(2)];
        let first = signer(0);
        let signature = first.sign(3, [0xa; wots::MESSAGE_LEN]).unwrap();
        assert!(verifies(&public_key, &[0xa; wots::MESSAGE_LEN], &signature));
        drop(first);
        let again = signer(0);
        let refused = SignError::Refused("leaf 3 holds the acknowledgement of another root".into());
        assert_eq!(again.sign(3, [0xb; wots::MESSAGE_LEN]), Err(refused.clone()));
        // The same root again gives the same signature, and the peers refuse the other root too.
        assert_eq!(again.sign(3, [0xa; wots::MESSAGE_LEN]), Ok(signature));
        assert_eq!(peers[0].sign(3, [0xb; wots::MESSAGE_LEN]), Err(refused.clone()));
        assert_eq!(
            peers[1].submit_with_quorum(3, [0xb; wots::MESSAGE_LEN], &[0, 2]).wait(),
            Err(refused)
        );
        // A leaf beyond the keys and a quorum without the operator are refused at once.
        let beyond = SignError::Refused("leaf 8 has no key".into());
        assert_eq!(again.sign(8, [0xa; wots::MESSAGE_LEN]), Err(beyond));
        let outside = again.submit_with_quorum(4, [0xa; wots::MESSAGE_LEN], &[1, 2]).wait();
        let outside_error = "operator 0 receives the request, so it must be in the quorum";
        assert_eq!(outside, Err(SignError::Refused(outside_error.into())));
    }

    #[test]
    fn with_a_silent_operator_a_signing_fails_by_its_timeout() {
        let dirs = temp_dirs(3);
        let keys = dealt(&dirs);
        let timeout = Duration::from_secs(1);
        let mut networks = net::memory(3);
        // Operator 2 has no signer and its network is gone: it never sends.
        drop(networks.pop());
        let signers: Vec<ThresholdSigner> = keys
            .into_iter()
            .zip(networks)
            .map(|(key, network)| {
                let records = dirs[network.id].join("records");
                ThresholdSigner::new(key, &records, network, timeout).unwrap()
            })
            .collect();
        // With operator 2 in the quorum, and also without it: the acknowledgements need all operators.
        for (leaf, quorum) in [(0, [0, 2]), (1, [0, 1])] {
            let started = Instant::now();
            let ticket = signers[0].submit_with_quorum(leaf, [1; wots::MESSAGE_LEN], &quorum);
            assert_eq!(ticket.poll(), None);
            assert_eq!(ticket.wait(), Err(SignError::Timeout));
            let elapsed = started.elapsed();
            assert!((timeout..timeout * 5).contains(&elapsed), "{elapsed:?}");
        }
    }

    /// Dealt key shares of 8 keys at `t`-of-`n`, from their directories.
    fn dealt_shape(n: usize, t: usize, dirs: &[TempDir]) -> Vec<KeyShare> {
        let (group, rng) = (crate::prawns::Group::shape(n, t).unwrap(), &mut StdRng::from_os_rng());
        let (all_seeds, k_ij) = dealer::secrets(&group, rng);
        dealer::deal(
            dirs,
            &group,
            rand::Rng::random(rng),
            &all_seeds,
            &k_ij,
            &crate::ranges::Ranges::prefix(8).unwrap(),
        );
        dirs.iter().map(|dir| KeyShare::from_prawns(dir).unwrap()).collect()
    }

    /// Signers of dealt `t`-of-`n` keys whose last `silent` operators have no signer and no network: they never send.
    fn with_silent(
        n: usize,
        t: usize,
        silent: usize,
        timeout: Duration,
        ack: Option<usize>,
    ) -> (Vec<ThresholdSigner>, Vec<TempDir>) {
        let dirs = temp_dirs(n);
        let keys = dealt_shape(n, t, &dirs);
        let mut networks = net::memory(n);
        networks.truncate(n - silent);
        let signers = keys
            .into_iter()
            .zip(networks)
            .map(|(key, network)| {
                let records = dirs[network.id].join("records");
                ThresholdSigner::with_ack_quorum(key, &records, network, timeout, ack).unwrap()
            })
            .collect();
        (signers, dirs)
    }

    #[test]
    fn at_3_of_5_one_silent_operator_leaves_signing_live_and_two_time_out() {
        let (signers, _dirs) = with_silent(5, 3, 1, TIMEOUT, None);
        let public_key = signers[0].public_key();
        // Operator 3 takes the request: its default quorum skips the silent operator 4 for operators 0 and 1.
        for (signer, leaf) in [(0, 0), (3, 1)] {
            let started = Instant::now();
            let signature = signers[signer].sign(leaf, [leaf as u8 + 7; wots::MESSAGE_LEN]).unwrap();
            assert!(verifies(&public_key, &[leaf as u8 + 7; wots::MESSAGE_LEN], &signature));
            assert!(started.elapsed() < TIMEOUT);
        }
        // A quorum that names the silent operator still waits for it.
        let (short, _short_dirs) = with_silent(5, 3, 1, Duration::from_secs(1), None);
        assert_eq!(
            short[0]
                .submit_with_quorum(2, [1; wots::MESSAGE_LEN], &[0, 1, 4])
                .wait(),
            Err(SignError::Timeout)
        );
        // With two silent operators, Q = 4 acknowledgements cannot come.
        let timeout = Duration::from_secs(1);
        let (signers, _two_dirs) = with_silent(5, 3, 2, timeout, None);
        let started = Instant::now();
        assert_eq!(signers[0].sign(0, [1; wots::MESSAGE_LEN]), Err(SignError::Timeout));
        assert!((timeout..timeout * 5).contains(&started.elapsed()));
    }

    #[test]
    fn at_3_of_4_one_silent_operator_times_out_with_the_default_quorum_and_signs_with_an_ack_quorum_of_3() {
        let timeout = Duration::from_secs(1);
        let (signers, _dirs) = with_silent(4, 3, 1, timeout, None);
        assert_eq!(signers[0].sign(0, [1; wots::MESSAGE_LEN]), Err(SignError::Timeout));
        let checked = serve::ack_quorum(4, 3, Some(3)).unwrap();
        assert_eq!(checked.tolerance, 1);
        assert!(checked.warning.unwrap().contains("stops only 1 equivocating operators"));
        let (signers, _live_dirs) = with_silent(4, 3, 1, TIMEOUT, Some(3));
        let public_key = signers[1].public_key();
        let signature = signers[1].sign(5, [2; wots::MESSAGE_LEN]).unwrap();
        assert!(verifies(&public_key, &[2; wots::MESSAGE_LEN], &signature));
    }

    #[test]
    fn a_signer_refuses_an_ack_quorum_outside_the_bounds() {
        let dirs = temp_dirs(5);
        let keys = dealt_shape(5, 3, &dirs);
        let network = net::memory(5).swap_remove(0);
        let key = keys.into_iter().next().unwrap();
        let refused = ThresholdSigner::with_ack_quorum(key, &dirs[0].join("records"), network, TIMEOUT, Some(6));
        let expected = "the acknowledgement quorum must be between t = 3 and n = 5, not 6";
        assert_eq!(refused.err().as_deref(), Some(expected));
    }

    #[test]
    fn all_operators_that_submit_one_duty_at_once_get_one_signature() {
        let dirs = temp_dirs(3);
        let keys = dealt(&dirs);
        let public_key = keys[0].public_key();
        let signers = signers(keys, &dirs, TIMEOUT);
        for leaf in 0..8 {
            let root = [leaf as u8 + 0x40; wots::MESSAGE_LEN];
            // Each operator starts its own acknowledgements and signing, with its default quorum.
            let tickets: Vec<Ticket> = signers.iter().map(|signer| signer.submit(leaf, root)).collect();
            let signatures: Vec<Signature> = tickets.into_iter().map(|ticket| ticket.wait().unwrap()).collect();
            assert!(signatures.iter().all(|signature| *signature == signatures[0]));
            assert!(verifies(&public_key, &root, &signatures[0]));
        }
    }

    /// With `T: Copy` both impls apply, so `<T as NotCopy<_>>::check` is ambiguous and does not compile: a call that
    /// compiles shows that `T` is not `Copy`.
    trait NotCopy<A> {
        fn check() {}
    }
    impl<T: ?Sized> NotCopy<()> for T {}
    struct IsCopy;
    impl<T: Copy> NotCopy<IsCopy> for T {}

    /// As [`NotCopy`], for `Clone`.
    trait NotClone<A> {
        fn check() {}
    }
    impl<T: ?Sized> NotClone<()> for T {}
    struct IsClone;
    impl<T: Clone> NotClone<IsClone> for T {}

    fn zeroized_on_drop<T: zeroize::ZeroizeOnDrop>() {}

    #[test]
    fn the_secret_types_are_neither_copy_nor_clone_and_are_zeroed_on_drop() {
        use crate::dkg::mpc::setup::{Keys, Parts};
        use crate::keystore::Share;
        use crate::prawns::Operator;
        <Operator as NotCopy<_>>::check();
        <Operator as NotClone<_>>::check();
        <Share as NotCopy<_>>::check();
        <Share as NotClone<_>>::check();
        <KeyShare as NotCopy<_>>::check();
        <KeyShare as NotClone<_>>::check();
        <Keys as NotClone<_>>::check();
        <Parts as NotClone<_>>::check();
        zeroized_on_drop::<Operator>();
        zeroized_on_drop::<Share>();
        zeroized_on_drop::<Keys>();
        zeroized_on_drop::<Parts>();
        // The buffers of the keystore, the files and the ceremony.
        zeroized_on_drop::<Zeroizing<[u8; 32]>>();
        let _: fn(&str) -> Zeroizing<Vec<u8>> = crate::keystore::encode_password;
        type Decrypt = fn(&crate::keystore::Crypto, &[u8], &[u8]) -> Result<Zeroizing<Vec<u8>>, String>;
        let _: Decrypt = crate::keystore::decrypt;
        let _: fn(&Path) -> Option<Zeroizing<[u8; 32]>> = store::try_read_vrf_seed;
        let _: fn(&Path) -> Option<Zeroizing<Vec<crate::prawns::Key>>> = store::read_mpc_keys;
        let _: fn(&Operator, &Group) -> Zeroizing<Vec<u8>> = Operator::bytes;
        let _: fn(&KeyShare) -> Option<&[u8; 32]> = KeyShare::vrf_seed;
    }

    #[test]
    fn the_debug_of_an_operator_and_of_a_secret_shows_no_key_byte() {
        let operator = Operator {
            id: 1,
            public_parameter: [7; wots::N],
            sk: vec![[0xab; 32]; 2],
            k_ij: vec![[0xcd; 32]; 3],
        };
        let debug = format!("{operator:?}");
        assert_eq!(
            debug,
            "Operator { id: 1, public_parameter: \"0707070707070707070707070707070707070707\", sk: [2 redacted keys], k_ij: [3 \
             redacted keys] }"
        );
        let share = crate::keystore::Share::of(&Group::new(2), &operator, Some(&[0xef; 32]));
        let debug = format!("{share:?}");
        assert_eq!(
            debug,
            "Share { threshold: 2, operators: 3, index: 1, term_seeds: [2 redacted keys], pair_keys: [3 redacted keys], \
             vrf_seed: Some(\"[redacted]\") }"
        );
    }

    /// `export_layout` writes the layout into the keystore, and `export` none.
    #[test]
    fn an_export_writes_the_layout_it_is_given() {
        let dirs = temp_dirs(3);
        dealt(&dirs);
        let (path, cache) = (dirs[0].join("keystore.json"), dirs[0].join("cache.ssz"));
        let keystore = export_layout(&dirs[0], &PASSWORD, FAST, 1, Some("gasper-v0"), &path, &cache).unwrap();
        assert_eq!(Keystore::read(&path).unwrap().layout.as_deref(), Some("gasper-v0"));
        assert!(KeyShare::from_keystore(&keystore, &PASSWORD, &cache).is_ok());
        let (path, cache) = (dirs[1].join("keystore.json"), dirs[1].join("cache.ssz"));
        let keystore = export(&dirs[1], &PASSWORD, FAST, 1, &path, &cache).unwrap();
        assert!(!keystore.to_json().contains("layout"));
    }

    /// Each refusal of the ERC's Loading section, in its order, for a dealt 2-of-3 key with a VRF tree over slots
    /// 0..=15. A keystore that fails two steps reports the earlier one.
    #[test]
    fn a_keystore_is_refused_by_each_loading_check_of_the_erc_in_order() {
        let dirs = temp_dirs(3);
        dealt(&dirs);
        let seed = [0x5e; 32];
        let vrf_root = lean_vrf::VrfKey::pruned(seed, 0..=15).unwrap().root();
        store::write_vrf_seed(&dirs[1], &seed);
        store::write_vrf_root(&dirs[1], 16, &vrf_root);
        let (path, cache) = (dirs[1].join("keystore.json"), dirs[1].join("cache.ssz"));
        let keystore = export(&dirs[1], &PASSWORD, FAST, 1, &path, &cache).unwrap();
        assert_eq!(
            keystore.vrf,
            Some(crate::keystore::VrfField {
                root: hex::encode(vrf_root),
                slots: LeafRange { first: 0, last: 15 }
            })
        );
        let load = |change: &dyn Fn(&mut Keystore)| {
            let mut changed = keystore.clone();
            change(&mut changed);
            // Sealed again, as a writer with the password would: the checks behind the checksum.
            changed.reseal(&PASSWORD);
            KeyShare::from_keystore(&changed, &PASSWORD, &cache).err()
        };
        // The share of the keystore, changed and encrypted again under the same clear fields.
        let reshare = |change: &dyn Fn(&mut Share)| {
            let mut share = keystore.decrypt(&PASSWORD).unwrap();
            change(&mut share);
            let mut changed = Keystore::new(&share, &keystore.public().unwrap(), &PASSWORD, FAST);
            changed.uuid = keystore.uuid.clone();
            KeyShare::from_keystore(&changed, &PASSWORD, &cache).err()
        };
        assert_eq!(load(&|_| {}), None);
        assert_eq!(reshare(&|_| {}), None);
        let wrong = Some("the password is wrong or the keystore is damaged".to_string());
        assert_eq!(
            KeyShare::from_keystore(&keystore, &crate::test_passwords::password("other"), &cache).err(),
            wrong
        );
        // 0. Every clear field a signer pins from sits under the checksum: changed without the password, it fails as a
        // wrong password does, before any later check.
        for change in [
            &(|k: &mut Keystore| k.index = 2) as &dyn Fn(&mut Keystore),
            &|k| k.chain_id = 2,
            &|k| k.leaves.0[0].last -= 1,
            &|k| k.cache.size += 1,
            &|k| k.cache.hash_tree_root = None,
            &|k| k.layout = Some("gasper-v0".into()),
            &|k| k.vrf.as_mut().unwrap().slots.last -= 1,
        ] {
            let mut changed = keystore.clone();
            change(&mut changed);
            assert_eq!(KeyShare::from_keystore(&changed, &PASSWORD, &cache).err(), wrong);
        }
        // A changed origin is refused before the KDF by the origin check, and by the checksum where that is bypassed.
        let mut dealer = keystore.clone();
        dealer.origin = Some("dealer".into());
        assert_eq!(dealer.decrypt(&PASSWORD).err(), wrong);
        assert_eq!(
            load(&|k| k.role = 1),
            Some("the keystore role 1 is not 0, a validator".into())
        );

        // 1. The version and the scheme, before the KDF: a KDF that cannot run is not reached.
        let other = Some("the keystore scheme Some(\"leanxmss\") is not \"leanxmss-threshold-prawns-v0\"".to_string());
        let broken_kdf = |k: &mut Keystore| k.crypto.kdf.function = "none".into();
        assert_eq!(load(&broken_kdf), Some("unknown kdf none".into()));
        assert_eq!(load(&|k| (broken_kdf(k), k.scheme = "leanxmss".into()).1), other);
        assert_eq!(
            load(&|k| (broken_kdf(k), k.version = 4).1),
            Some("the keystore version Some(4) is not 5".into())
        );

        // 2. The share against the clear fields.
        let shape = Some("the share does not match the threshold, operators or index of the keystore".to_string());
        assert_eq!(load(&|k| k.index = 2), shape);
        assert_eq!(load(&|k| k.threshold = 3), shape);
        assert_eq!(reshare(&|share| share.index = 2), shape);
        let parameter = Some("the public parameter of the share is not the first half of pubkey".to_string());
        // The hex of P is the first half of pubkey, of the root the second.
        assert_eq!(load(&|k| k.pubkey.replace_range(..2, "00")), parameter);
        assert_eq!(reshare(&|share| share.public_parameter[0] ^= 1), parameter);
        assert_eq!(
            reshare(&|share| share.term_seeds.pop().map(drop).unwrap()),
            Some("the share has 1 term seeds, not C(2, 1) = 2".into())
        );
        assert_eq!(
            reshare(&|share| share.pair_keys.push([0; 32])),
            Some("the share has 4 pair keys, not 3".into())
        );
        assert_eq!(
            reshare(&|share| share.pair_keys[1] = [1; 32]),
            Some("the pair key of the share at its index 1 is not zero".into())
        );
        assert_eq!(
            reshare(&|share| share.vrf_seed = None),
            Some("the keystore has a vrf and the share no VRF seed".into())
        );
        assert_eq!(
            load(&|k| k.vrf = None),
            Some("the share has a VRF seed and the keystore no vrf".into())
        );
        assert!(
            reshare(&|share| share.term_seeds.push([0; 32]))
                .unwrap()
                .contains("term seeds")
        );

        // 3. The leaf ranges; a keystore that fails step 2 too reports step 2.
        let empty = |k: &mut Keystore| k.leaves = Leaves(vec![]);
        assert!(
            load(&empty)
                .unwrap()
                .contains("the keystore leaves: a key covers at least one range")
        );
        assert_eq!(load(&|k| (empty(k), k.index = 2).1), shape);
        let unsorted = Leaves(vec![LeafRange { first: 9, last: 9 }, LeafRange { first: 0, last: 7 }]);
        assert!(load(&|k| k.leaves = unsorted.clone()).unwrap().contains("not sorted"));

        // 4. The cache; a keystore that fails step 3 too reports step 3.
        let size = keystore.cache.size;
        assert_eq!(
            load(&|k| k.cache.size += 1),
            Some(format!(
                "the cache has {size} bytes, not the cache.size {} of the keystore",
                size + 1
            ))
        );
        assert!(
            load(&|k| (empty(k), k.cache.size += 1).1)
                .unwrap()
                .contains("the keystore leaves")
        );
        assert_eq!(
            load(&|k| k.cache.sha256.replace_range(..2, "00")),
            Some("the SHA-256 of the cache is not the cache.sha256 of the keystore".into())
        );
        assert_eq!(
            load(&|k| k.leaves = Leaves(vec![LeafRange { first: 0, last: 15 }])),
            Some("the cache has the leaves [0, 7], the keystore [0, 15]".into())
        );
        assert_eq!(
            load(&|k| k.pubkey.replace_range(40..42, "00")),
            Some("the root of the cache is not the second half of pubkey".into())
        );

        // 5. The VRF root; a keystore that fails step 4 too reports step 4.
        let vrf = Some("the VRF seed over vrf.slots does not give vrf.root".to_string());
        let other_root = |k: &mut Keystore| k.vrf.as_mut().unwrap().root.replace_range(..2, "00");
        assert_eq!(load(&other_root), vrf);
        assert_eq!(load(&|k| k.vrf.as_mut().unwrap().slots.last = 31), vrf);
        assert_eq!(
            load(&|k| k.vrf.as_mut().unwrap().slots = LeafRange { first: 3, last: 2 }),
            Some("the vrf slots are not valid".into())
        );
        assert!(
            load(&|k| (other_root(k), k.cache.size += 1).1)
                .unwrap()
                .contains("cache.size")
        );
    }
}
