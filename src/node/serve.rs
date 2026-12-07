//! This module runs an operator. An admin command starts a session, and the operator announces the
//! session to the other operators of the session.
//!
//! - An admin sign request first runs the agreement on `(leaf, message)` with all operators, and then the 2 signing
//!   rounds with the quorum. The note assumes this agreement by consensus.
//! - The PoC does the agreement with one exchange of acknowledgements. A signer signs only a message that `Q = ⌊(n +
//!   f)/2⌋ + 1` operators acknowledged, and each operator acknowledges one message for each leaf.
//! - Without the agreement, two quorums that share only corrupt operators can sign two messages at one key.
//! - The count follows the condition `t > (n + f)/2` of PRAWNS (ePrint 2026/2142), applied to the acknowledgements. The
//!   exchange is not in PRAWNS or in the leanSPHINCS prototype.
//! - An operator runs the acknowledgement session of a peer to its end before it takes the next announcement of that
//!   peer, so the signing session that follows finds the certificate.

use std::path::{Path, PathBuf};
use std::sync::Arc;
use std::sync::atomic::{AtomicU32, Ordering};
use std::{fs, future};

use rand::SeedableRng;
use rand::rngs::StdRng;
use tokio::net::TcpListener;
use tokio::sync::Mutex;
use tokio::task;
use tracing::{info, instrument};

use crate::dkg::{self, Settings};
use crate::node::net::{self, Network};
use crate::node::store::{self, Tree, record};
use crate::prawns::{self, ChainRow, Group, Operator};
use crate::wots::{self, Digest, MAX_KEYS, Message};

pub type Outcome = Result<Vec<u8>, String>;

pub enum Session {
    Keygen {
        leaves: u32,
        /// The VRF tree covers slots `0..vrf_slots`; none at 0.
        vrf_slots: u32,
    },
    Sign {
        leaf: u32,
        quorum: Vec<usize>,
        message: Vec<u8>,
    },
    Acknowledge {
        leaf: u32,
        message: Vec<u8>,
    },
}

impl Session {
    fn participants(&self, n: usize) -> Vec<usize> {
        match self {
            Session::Sign { quorum, .. } => quorum.clone(),
            _ => (0..n).collect(),
        }
    }

    pub fn bytes(&self) -> Vec<u8> {
        let (kind, number, message) = match self {
            Session::Keygen { leaves, vrf_slots } => (0, *leaves, vrf_slots.to_le_bytes().to_vec()),
            Session::Sign { leaf, quorum, message } => (2, *leaf, [members(quorum), message.clone()].concat()),
            Session::Acknowledge { leaf, message } => (3, *leaf, message.clone()),
        };
        [&[kind][..], &number.to_le_bytes(), &message].concat()
    }

    pub fn parse(bytes: &[u8]) -> Session {
        let number = u32::from_le_bytes(bytes[1..5].try_into().unwrap());
        match bytes[0] {
            0 => Session::Keygen {
                leaves: number,
                vrf_slots: bytes.get(5..9).map_or(0, |b| u32::from_le_bytes(b.try_into().unwrap())),
            },
            2 => {
                let (quorum, message) = parse_members(&bytes[5..]);
                Session::Sign {
                    leaf: number,
                    quorum,
                    message: message.to_vec(),
                }
            }
            _ => Session::Acknowledge {
                leaf: number,
                message: bytes[5..].to_vec(),
            },
        }
    }
}

fn members(ids: &[usize]) -> Vec<u8> {
    [vec![ids.len() as u8], ids.iter().map(|&j| j as u8).collect()].concat()
}

fn parse_members(bytes: &[u8]) -> (Vec<usize>, &[u8]) {
    let count = bytes[0] as usize;
    let ids = bytes[1..1 + count].iter().map(|&j| j as usize).collect();
    (ids, &bytes[1 + count..])
}

struct Server {
    id: usize,
    dir: PathBuf,
    network: Arc<Network>,
    settings: Settings,
    sessions: AtomicU32,
    announcing: Mutex<()>,
    /// The lock of the key generation, from the check of the key to the write of its files.
    keygen: Mutex<()>,
}

impl Server {
    async fn start(&self, request: &Session) -> Outcome {
        let session = self.session(request)?;
        if let Session::Sign { leaf, message, .. } = &session {
            let acknowledge = Session::Acknowledge {
                leaf: *leaf,
                message: message.clone(),
            };
            self.announce(&acknowledge).await?;
        }
        self.announce(&session).await
    }

    async fn announce(&self, session: &Session) -> Outcome {
        // The top byte holds the operator number plus one. So for fewer than `2^24` sessions on
        // each operator, the session numbers of different operators differ and none is 0.
        let session_id = (self.id as u32 + 1) << 24 | self.sessions.fetch_add(1, Ordering::Relaxed);
        let announcement = net::pack(&[&session_id.to_le_bytes()[..], &session.bytes()].concat());
        // The lock gives all peers the announcements of this operator in one order. Else two
        // acknowledgement sessions can wait for each other.
        let sending = self.announcing.lock().await;
        for j in session.participants(self.network.n) {
            if j != self.id {
                self.network.send(j, 0, announcement.clone());
            }
        }
        drop(sending);
        self.run(session_id, session).await
    }

    fn session(&self, request: &Session) -> Result<Session, String> {
        let key = store::key_exists(&self.dir);
        match *request {
            Session::Keygen { .. } if key => Err("the key exists".into()),
            Session::Keygen { leaves, .. } if !leaves.is_power_of_two() || leaves > MAX_KEYS => {
                Err(format!("the leaves must be a power of two up to {MAX_KEYS}"))
            }
            Session::Keygen { vrf_slots, .. } if vrf_slots > 1 << lean_vrf::VRF_TREE_DEPTH => {
                Err(format!("the VRF slots must be at most 2^{}", lean_vrf::VRF_TREE_DEPTH))
            }
            Session::Keygen { leaves, vrf_slots } => Ok(Session::Keygen { leaves, vrf_slots }),
            _ if !key => Err("no key, run dkg first".into()),
            Session::Sign { ref message, .. } if message.len() != 32 => Err("the message must be 32 bytes".into()),
            Session::Sign { leaf, .. } if leaf as usize >= Tree::open(&self.dir).keys => {
                Err(format!("leaf {leaf} has no key"))
            }
            Session::Sign {
                leaf,
                ref quorum,
                ref message,
            } => {
                let (n, t) = (self.network.n, self.network.n.div_ceil(2));
                let mut quorum = if quorum.is_empty() {
                    (0..t).collect()
                } else {
                    quorum.clone()
                };
                quorum.sort();
                quorum.dedup();
                if quorum.len() != t || quorum.iter().any(|&j| j >= n) {
                    return Err(format!("the quorum must be {t} distinct operators below {n}"));
                }
                if !quorum.contains(&self.id) {
                    return Err(format!(
                        "operator {} receives the request, so it must be in the quorum",
                        self.id
                    ));
                }
                Ok(Session::Sign {
                    leaf,
                    quorum,
                    message: message.clone(),
                })
            }
            Session::Acknowledge { .. } => Err("an admin request is a dkg or a sign request".into()),
        }
    }

    async fn run(&self, session_id: u32, session: &Session) -> Outcome {
        let network = self.network.session(session_id);
        match session {
            Session::Keygen { leaves, vrf_slots } => {
                let _writing = self.keygen.lock().await;
                match store::key_exists(&self.dir) {
                    true => Err("the key exists".into()),
                    false => {
                        let rng = &mut StdRng::from_os_rng();
                        dkg::keygen(&self.dir, &network, *leaves, *vrf_slots, &self.settings, rng).await
                    }
                }
            }
            Session::Sign { leaf, quorum, message } => sign(&self.dir, &network, *leaf, quorum, message).await,
            Session::Acknowledge { leaf, message } => acknowledge(&self.dir, &network, *leaf, message).await,
        }
    }
}

pub async fn serve(address: &str, admin: Option<&str>, peers: Vec<String>, dir: PathBuf, settings: Settings) {
    let mut addresses = [peers, vec![address.to_string()]].concat();
    // Each operator takes the rank of its address among all addresses, in string order, as its
    // number.
    addresses.sort();
    let (id, n) = (addresses.iter().position(|a| a == address).unwrap(), addresses.len());
    if Operator::exists(&dir) {
        assert_eq!(Operator::load(&dir).1.id, id, "the key belongs to another operator");
    }
    let listener = std::net::TcpListener::bind(address).unwrap();
    let network = task::spawn_blocking(move || net::connect(id, listener, addresses))
        .await
        .unwrap();
    let server = Arc::new(Server {
        id,
        dir,
        network,
        settings,
        sessions: AtomicU32::new(0),
        announcing: Mutex::new(()),
        keygen: Mutex::new(()),
    });
    for j in (0..n).filter(|&j| j != id) {
        let mut announcements = server.network.receiver(j, 0);
        let server = server.clone();
        tokio::spawn(async move {
            while let Some(words) = announcements.recv().await {
                let announcement = net::unpack(&words);
                let session_id = u32::from_le_bytes(announcement[..4].try_into().unwrap());
                let session = Session::parse(&announcement[4..]);
                let acknowledgement = matches!(session, Session::Acknowledge { .. });
                let server = server.clone();
                let run = async move {
                    if let Err(error) = server.run(session_id, &session).await {
                        info!("{error}");
                    }
                };
                if acknowledgement {
                    run.await
                } else {
                    tokio::spawn(run);
                }
            }
        });
    }
    info!("operator {id} of {n} is ready");
    let Some(admin) = admin else {
        return future::pending().await;
    };
    let commands = TcpListener::bind(admin).await.unwrap();
    info!("admin commands on {admin}");
    loop {
        let (mut stream, _) = commands.accept().await.unwrap();
        let server = server.clone();
        tokio::spawn(async move {
            let request = Session::parse(&net::read_frame(&mut stream).await);
            let reply = match server.start(&request).await {
                Ok(bytes) => [vec![0], bytes].concat(),
                Err(error) => [vec![1], error.into_bytes()].concat(),
            };
            net::write_frame(&mut stream, &reply).await;
        });
    }
}

/// The key share of the operator, the public key, the rows and the commitment of `leaf`, and its authentication path,
/// the last part of the signature.
#[instrument(skip_all)]
fn load(dir: &Path, leaf: u32) -> (Group, Operator, Vec<u8>, Vec<ChainRow>, Digest, Vec<u8>) {
    let (group, operator) = Operator::load(dir);
    let pk = store::read_pk(dir);
    let tree = Tree::open(dir);
    let leaf = leaf as usize;
    assert!(leaf < tree.keys, "leaf {leaf} has no key");
    (
        group,
        operator,
        pk,
        tree.cpk(leaf),
        tree.commitment(leaf),
        tree.path(leaf),
    )
}

#[instrument(skip_all, fields(leaf = leaf))]
pub async fn sign(dir: &Path, network: &Arc<Network>, leaf: u32, quorum: &[usize], message: &[u8]) -> Outcome {
    certified(dir, leaf, message)?;
    let message: &Message = message.try_into().map_err(|_| "the message must be 32 bytes")?;
    let (group, operator, pk, cpk, commitment, path) = load(dir, leaf);
    let mut channel = network.channel_among(quorum);
    let wots = prawns::sign(
        &mut channel,
        &group,
        &operator,
        quorum,
        leaf,
        message,
        (&cpk, &commitment),
    )
    .await?;
    // The layout of a leanXMSS signature: the leaf index, the randomizer, the chain values and the path.
    let signature = [&leaf.to_le_bytes()[..], &wots, &path].concat();
    match wots::verify(&pk, message, &signature) {
        true => Ok(signature),
        false => Err("the signature does not verify".into()),
    }
}

/// The exchange of acknowledgements. It certifies `(leaf, message)` when `Q` operators acknowledge
/// exactly this pair.
#[instrument(skip_all, fields(leaf = leaf))]
pub async fn acknowledge(dir: &Path, network: &Arc<Network>, leaf: u32, message: &[u8]) -> Outcome {
    let (n, f) = (network.n, network.n / 2);
    let q = (n + f) / 2 + 1;
    let own = match message.len() {
        32 => record(dir, &format!("acknowledgement{leaf}"), message),
        _ => Err("the message must be 32 bytes".into()),
    };
    // An operator that refuses still takes part with an empty acknowledgement, so the others can
    // count the rest.
    let pair = [&leaf.to_le_bytes()[..], message].concat();
    let acknowledgement = match own {
        Ok(()) => pair.clone(),
        Err(_) => vec![],
    };
    let received = network.channel().exchange_bytes(vec![acknowledgement; n]).await?;
    own?;
    let count = (0..n).filter(|&j| j == network.id || received[j] == pair).count();
    if count < q {
        return Err(format!("{count} of the {q} needed operators acknowledge"));
    }
    record(dir, &format!("certificate{leaf}"), message)?;
    Ok(vec![])
}

/// The operator signs `(leaf, message)` only when its acknowledgement and its certificate both hold
/// `message`. The acknowledgement is durable before it goes out, so a certificate that a crash
/// damaged cannot name another message.
pub fn certified(dir: &Path, leaf: u32, message: &[u8]) -> Result<(), String> {
    let holds = |name: &str| fs::read(dir.join(format!("{name}{leaf}"))).is_ok_and(|bytes| bytes == message);
    match holds("acknowledgement") && holds("certificate") {
        true => Ok(()),
        false => Err(format!("leaf {leaf} has no certificate for this message")),
    }
}

#[cfg(test)]
mod tests {
    use std::sync::Barrier;
    use std::thread;

    use crate::dealer;
    use crate::dkg::tests::settings;
    use crate::node::serve::*;
    use crate::node::store::tests::{temp_dir, temp_dirs};
    use crate::prawns::tests::{local_networks, networks};

    fn server(dir: &Path, network: Arc<Network>) -> Server {
        Server {
            id: network.id,
            dir: dir.to_path_buf(),
            network,
            settings: settings(dkg::BATCH_SIZE),
            sessions: AtomicU32::new(0),
            announcing: Mutex::new(()),
            keygen: Mutex::new(()),
        }
    }

    fn uncertified<T>(leaf: u32) -> Result<T, String> {
        Err(format!("leaf {leaf} has no certificate for this message"))
    }

    fn refused<T>() -> Result<T, String> {
        Err("acknowledgement7 holds another message or an incomplete record".into())
    }

    #[test]
    fn a_second_message_at_a_leaf_gets_no_acknowledgement_no_certificate_and_no_signature() {
        let dirs = temp_dirs(3);
        let outcomes = local_networks(2, async |network, _| {
            let dir = &dirs[network.id];
            let first = acknowledge(dir, &network, 7, &[1; 32]).await;
            let second = acknowledge(dir, &network, 7, &[2; 32]).await;
            // Leaf 9 has no record, and no operator has a key. So the signer refuses before it loads a key.
            let signature = sign(dir, &network, 9, &[0, 1], &[1; 32]).await;
            let short = (acknowledge(dir, &network, 8, &[]).await, certified(dir, 8, &[]));
            (first, second, certified(dir, 7, &[2; 32]), signature, short)
        });
        let short = (Err("the message must be 32 bytes".to_string()), uncertified(8));
        let expected = (Ok(vec![]), refused(), uncertified(7), uncertified(9), short);
        assert_eq!(outcomes, vec![expected; 3]);
    }

    #[test]
    fn a_certificate_counts_only_with_an_acknowledgement_of_the_same_message() {
        let dir = temp_dir();
        record(&dir, "certificate7", &[2; 32]).unwrap();
        let alone = certified(&dir, 7, &[2; 32]);
        record(&dir, "acknowledgement7", &[1; 32]).unwrap();
        let outcomes = [alone, certified(&dir, 7, &[1; 32]), certified(&dir, 7, &[2; 32])];
        assert_eq!(outcomes, [uncertified(7), uncertified(7), uncertified(7)]);
    }

    #[test]
    fn at_3_of_5_four_acknowledgements_certify_and_three_do_not() {
        // The last `refusers` operators hold an acknowledgement of another message at leaf 7.
        let short = Err("3 of the 4 needed operators acknowledge".to_string());
        for (refusers, acknowledged) in [(1, Ok(vec![])), (2, short)] {
            let dirs = temp_dirs(5);
            let outcomes = local_networks(3, async |network, _| {
                let dir = &dirs[network.id];
                if network.id + refusers >= 5 {
                    record(dir, "acknowledgement7", &[2; 32]).unwrap();
                }
                (
                    acknowledge(dir, &network, 7, &[1; 32]).await,
                    certified(dir, 7, &[1; 32]),
                )
            });
            let certificate = acknowledged.clone().map(|_| ()).or(uncertified(7));
            let expected = [
                vec![(acknowledged, certificate); 5 - refusers],
                vec![(refused(), uncertified(7)); refusers],
            ];
            assert_eq!(outcomes, expected.concat(), "{refusers} refusers");
        }
    }

    #[test]
    fn one_message_at_two_leaves_gets_no_certificate() {
        let dirs = temp_dirs(3);
        let outcomes = local_networks(2, async |network, _| {
            let (dir, leaf) = (&dirs[network.id], if network.id == 0 { 8 } else { 7 });
            (
                acknowledge(dir, &network, leaf, &[1; 32]).await,
                certified(dir, leaf, &[1; 32]),
            )
        });
        let short = |count| Err(format!("{count} of the 3 needed operators acknowledge"));
        let expected = [vec![(short(1), uncertified(8))], vec![(short(2), uncertified(7)); 2]];
        assert_eq!(outcomes, expected.concat());
    }

    #[test]
    fn a_directory_of_the_dealer_admits_a_sign_request_at_its_keys_and_no_ceremony() {
        let dirs = temp_dirs(3);
        // The dealer gives the tree the next power of two of 3 keys.
        dealer::keygen(&dirs, 3, &mut StdRng::from_os_rng());
        let outcomes = local_networks(2, async |network, _| {
            let server = server(&dirs[network.id], network);
            let sign = |leaf| Session::Sign {
                leaf,
                quorum: vec![server.id, (server.id + 1) % 3],
                message: vec![3; 32],
            };
            [
                sign(3),
                sign(4),
                sign(1 << 16),
                Session::Keygen {
                    leaves: 1,
                    vrf_slots: 0,
                },
            ]
            .map(|request| server.session(&request).err())
        });
        let expected = [
            None,
            Some("leaf 4 has no key"),
            Some("leaf 65536 has no key"),
            Some("the key exists"),
        ]
        .map(|error| error.map(String::from));
        assert_eq!(outcomes, vec![expected; 3]);
    }

    /// The DKG of a `t`-of-`(2t - 1)` key with 8 keys, and quorum signatures of distinct messages at leaves 0, 1, 2
    /// and 7. Each signature passes the unmodified verifier of leanVM, and fails for another message. A second message
    /// at a used leaf gets no acknowledgement.
    fn a_dkg_of_8_keys_signs_at_its_leaves_and_each_signature_passes_the_upstream_verifier(t: usize) {
        dkg_of_8_keys_signs(t, false)
    }

    /// The VRF root that a DKG with 64 VRF slots gives is the root of the VRF tree of the stored seed, and a proof of
    /// that tree verifies against it.
    fn check_vrf(dir: &std::path::Path, root: &[u8]) {
        let seed = store::read_vrf_seed(dir);
        let key = lean_vrf::VrfKey::pruned(seed, 0..64).unwrap();
        assert_eq!(key.root().as_slice(), root);
        assert!(lean_vrf::verify_vrf_proof(&key.root(), 5, &key.proof(5).unwrap()));
    }

    /// As above, over the in-memory transport (`in_memory`) or TCP.
    fn dkg_of_8_keys_signs(t: usize, in_memory: bool) {
        let dirs = temp_dirs(2 * t - 1);
        let quorum: Vec<usize> = (0..t).collect();
        let leaves = [0u32, 1, 2, 7];
        let outcomes = networks(in_memory, t, async |network, _| {
            let server = server(&dirs[network.id], network);
            let reply = server
                .run(
                    1,
                    &Session::Keygen {
                        leaves: 8,
                        vrf_slots: 64,
                    },
                )
                .await
                .unwrap();
            let pk = reply[..32].to_vec();
            check_vrf(&server.dir, &reply[32..]);
            let (_, operator) = Operator::load(&server.dir);
            assert_eq!(
                (pk.len(), &pk[16..]),
                (lean_xmss::PUB_KEY_SIZE, &operator.public_parameter[..])
            );
            let public_key = lean_xmss::LeanXmssPublicKey::from_bytes(pk.as_slice().try_into().unwrap());
            let mut signatures = vec![];
            for (k, &leaf) in (2..).step_by(2).zip(&leaves) {
                let message = [leaf as u8 + 1; 32];
                let acknowledge = Session::Acknowledge {
                    leaf,
                    message: message.to_vec(),
                };
                server.run(k, &acknowledge).await.unwrap();
                if !quorum.contains(&server.id) {
                    continue;
                }
                let sign = Session::Sign {
                    leaf,
                    quorum: quorum.clone(),
                    message: message.to_vec(),
                };
                let bytes = server.run(k + 1, &sign).await.unwrap();
                let signature = lean_xmss::LeanXmssSignature::from_bytes(bytes.as_slice().try_into().unwrap());
                assert_eq!(signature.leaf_index(), leaf);
                assert!(lean_xmss::verify(&public_key, &message, &signature));
                assert!(!lean_xmss::verify(&public_key, &[0; 32], &signature));
                signatures.push(bytes);
            }
            let again = Session::Acknowledge {
                leaf: 0,
                message: vec![9; 32],
            };
            let refused = server.run(20, &again).await.unwrap_err();
            (pk, signatures, refused)
        });
        for (id, (pk, signatures, refused)) in outcomes.iter().enumerate() {
            assert_eq!(*pk, outcomes[0].0);
            let signed = if quorum.contains(&id) { leaves.len() } else { 0 };
            assert_eq!(signatures.len(), signed);
            assert!(
                signatures
                    .iter()
                    .all(|signature| signature.len() == lean_xmss::SIG_SIZE)
            );
            assert_eq!(
                refused,
                "acknowledgement0 holds another message or an incomplete record"
            );
        }
    }

    #[test]
    fn a_dkg_of_8_keys_at_2_of_3_signs_at_its_leaves_and_each_signature_passes_the_upstream_verifier() {
        a_dkg_of_8_keys_signs_at_its_leaves_and_each_signature_passes_the_upstream_verifier(2);
    }

    #[test]
    fn over_the_in_memory_transport_a_dkg_of_8_keys_at_2_of_3_signs_and_passes_the_upstream_verifier() {
        dkg_of_8_keys_signs(2, true);
    }

    #[test]
    fn a_dkg_of_8_keys_at_3_of_5_signs_at_its_leaves_and_each_signature_passes_the_upstream_verifier() {
        a_dkg_of_8_keys_signs_at_its_leaves_and_each_signature_passes_the_upstream_verifier(3);
    }

    #[test]
    fn a_key_with_4_keys_signs_at_leaf_0_and_refuses_a_second_key_and_a_request_with_no_key() {
        let (dirs, message, quorum) = (temp_dirs(3), [3; 32], vec![0, 1]);
        let outcomes = local_networks(2, async |network, _| {
            // The key ceremony makes the directory of the operator.
            let server = server(&dirs[network.id].join("sk"), network);
            let sign = |leaf| Session::Sign {
                leaf,
                quorum: quorum.clone(),
                message: message.to_vec(),
            };
            let no_key = [
                sign(0),
                Session::Keygen {
                    leaves: 3,
                    vrf_slots: 0,
                },
            ]
            .map(|request| server.session(&request).err().unwrap());
            let acknowledge = Session::Acknowledge {
                leaf: 0,
                message: message.to_vec(),
            };
            // Two first requests at one operator run one after the other, so the second finds the key.
            let keygen = Session::Keygen {
                leaves: 4,
                vrf_slots: 0,
            };
            let (pk, second) = tokio::join!(server.run(1, &keygen), server.run(7, &keygen));
            assert_eq!(second, Err("the key exists".to_string()));
            let pk = pk.unwrap();
            server.run(3, &acknowledge).await.unwrap();
            let verifies = match quorum.contains(&server.id) {
                true => Some(wots::verify(&pk, &message, &server.run(4, &sign(0)).await.unwrap())),
                false => None,
            };
            let refused = [sign(4), keygen].map(|request| server.session(&request).err().unwrap());
            (no_key, verifies, refused)
        });
        let no_key = [
            "no key, run dkg first",
            "the leaves must be a power of two up to 2147483648",
        ]
        .map(String::from);
        let refused = ["leaf 4 has no key", "the key exists"].map(String::from);
        let expected = [Some(true), Some(true), None].map(|verifies| (no_key.clone(), verifies, refused.clone()));
        assert_eq!(outcomes, expected);
    }

    #[test]
    fn a_session_keeps_its_fields_in_the_announcement() {
        let (quorum, message) = (vec![0, 2], vec![3; 32]);
        let sessions = [
            Session::Keygen {
                leaves: 4096,
                vrf_slots: 0,
            },
            Session::Sign {
                leaf: 9,
                quorum,
                message: message.clone(),
            },
            Session::Acknowledge { leaf: 9, message },
        ];
        let bytes = [
            vec![0, 0, 16, 0, 0, 0, 0, 0, 0],
            [&[2, 9, 0, 0, 0, 2, 0, 2][..], &[3; 32]].concat(),
            [&[3, 9, 0, 0, 0][..], &[3; 32]].concat(),
        ];
        for (session, bytes) in sessions.iter().zip(bytes) {
            assert_eq!(session.bytes(), bytes);
            assert_eq!(Session::parse(&bytes).bytes(), bytes);
        }
    }

    #[test]
    fn of_two_concurrent_messages_at_a_leaf_exactly_one_is_acknowledged() {
        let dir = temp_dir();
        for leaf in 0..64 {
            let name = format!("acknowledgement{leaf}");
            let barrier = Barrier::new(2);
            let outcomes: Vec<_> = thread::scope(|s| {
                let handles: Vec<_> = [[1; 32], [2; 32]]
                    .map(|message| {
                        let (dir, name, barrier) = (&*dir, &name, &barrier);
                        s.spawn(move || {
                            barrier.wait();
                            record(dir, name, &message).ok().map(|()| message)
                        })
                    })
                    .into_iter()
                    .collect();
                handles.into_iter().map(|h| h.join().unwrap()).collect()
            });
            let acknowledged: Vec<[u8; 32]> = outcomes.into_iter().flatten().collect();
            assert_eq!(acknowledged.len(), 1);
            for message in acknowledged {
                assert_eq!(fs::read(dir.join(&name)).unwrap(), message);
            }
        }
    }
}
