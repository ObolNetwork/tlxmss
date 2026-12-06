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
use crate::wots::{self, Digest, KEYS, Layer};

pub type Outcome = Result<Vec<u8>, String>;

pub enum Session {
    KeygenTop {
        leaves: u32,
    },
    KeygenBottom {
        bottom: u32,
        leaves: u32,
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
            Session::KeygenTop { leaves } => (0, *leaves, vec![]),
            Session::KeygenBottom { bottom, leaves } => (1, *bottom, leaves.to_le_bytes().to_vec()),
            Session::Sign { leaf, quorum, message } => (2, *leaf, [members(quorum), message.clone()].concat()),
            Session::Acknowledge { leaf, message } => (3, *leaf, message.clone()),
        };
        [&[kind][..], &number.to_le_bytes(), &message].concat()
    }

    pub fn parse(bytes: &[u8]) -> Session {
        let number = u32::from_le_bytes(bytes[1..5].try_into().unwrap());
        match bytes[0] {
            0 => Session::KeygenTop { leaves: number },
            1 => Session::KeygenBottom {
                bottom: number,
                leaves: u32::from_le_bytes(bytes[5..9].try_into().unwrap()),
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
    /// The lock of the first key generation, from the check of the key to the write of its files.
    keygen_top: Mutex<()>,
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
        let top_keys = || store::top_keys(&self.dir);
        match *request {
            Session::KeygenTop { .. } if key => Err("the key exists".into()),
            Session::KeygenTop { leaves } | Session::KeygenBottom { leaves, .. }
                if !leaves.is_power_of_two() || leaves as usize > KEYS =>
            {
                Err(format!("the leaves must be a power of two up to {KEYS}"))
            }
            Session::KeygenTop { leaves } => Ok(Session::KeygenTop { leaves }),
            _ if !key => Err("no key, run dkg --top first".into()),
            Session::KeygenBottom { bottom, .. } if bottom as usize >= top_keys().unwrap_or(0) => {
                Err("the bottom tree index must be less than the count of the top keys".into())
            }
            Session::KeygenBottom { bottom, .. } if store::tree_file(&self.dir, bottom).exists() => {
                Err(format!("bottom tree {bottom} exists"))
            }
            Session::KeygenBottom { bottom, leaves } => {
                store::admit(&self.dir, bottom, leaves).map(|()| Session::KeygenBottom { bottom, leaves })
            }
            Session::Sign { ref message, .. } if message.len() != 32 => Err("the message must be 32 bytes".into()),
            Session::Sign { leaf, .. }
                if top_keys().is_some_and(|count| wots::layer_index(leaf, 1) as usize >= count) =>
            {
                Err(format!("leaf {leaf} has no key"))
            }
            Session::Sign { leaf, .. } if !store::tree_file(&self.dir, wots::layer_index(leaf, 1)).exists() => {
                let bottom = wots::layer_index(leaf, 1);
                Err(match store::recorded(&self.dir, bottom)? {
                    Some(count) if leaf as usize % KEYS >= count as usize => format!("leaf {leaf} has no key"),
                    Some(count) => format!("no bottom tree {bottom}, run dkg --bottom {bottom} --leaves {count} first"),
                    None => format!("no bottom tree {bottom}, run dkg --bottom {bottom} first"),
                })
            }
            Session::Sign { leaf, .. }
                if leaf as usize % KEYS >= Tree::open(&self.dir, wots::layer_index(leaf, 1)).keys =>
            {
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
            Session::KeygenTop { leaves } => {
                let _writing = self.keygen_top.lock().await;
                match store::key_exists(&self.dir) {
                    true => Err("the key exists".into()),
                    false => {
                        dkg::keygen_top(&self.dir, &network, *leaves, &self.settings, &mut StdRng::from_os_rng()).await
                    }
                }
            }
            Session::KeygenBottom { bottom, leaves } => {
                dkg::keygen_bottom(&self.dir, &network, *bottom, *leaves, &self.settings).await?;
                Ok(store::read_pk(&self.dir))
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
        keygen_top: Mutex::new(()),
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

/// The key share of the operator, the public key, the rows and the commitment of `leaf`, and the
/// part of the signature after the bottom layer signature.
#[instrument(skip_all)]
fn load(dir: &Path, leaf: u32) -> (Group, Operator, Vec<u8>, Vec<ChainRow>, Digest, Vec<u8>) {
    let (group, operator) = Operator::load(dir);
    let pk = store::read_pk(dir);
    let tree = Tree::open(dir, wots::layer_index(leaf, 1));
    let tree_leaf = leaf as usize % wots::KEYS;
    assert!(tree_leaf < tree.keys, "leaf {leaf} has no key");
    let rest = [tree.path(tree_leaf), tree.top_signature()].concat();
    (
        group,
        operator,
        pk,
        tree.cpk(tree_leaf),
        tree.commitment(tree_leaf),
        rest,
    )
}

#[instrument(skip_all, fields(leaf = leaf))]
pub async fn sign(dir: &Path, network: &Arc<Network>, leaf: u32, quorum: &[usize], message: &[u8]) -> Outcome {
    certified(dir, leaf, message)?;
    let (group, operator, pk, cpk, commitment, rest) = load(dir, leaf);
    let mut channel = network.channel_among(quorum);
    let key = (Layer::Bottom, leaf);
    let bottom = prawns::sign(
        &mut channel,
        &group,
        &operator,
        quorum,
        key,
        message,
        (&cpk, &commitment),
    )
    .await?;
    let signature = [&leaf.to_le_bytes()[..], &bottom, &rest].concat();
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
    use crate::dkg::tests::{aborts, settings};
    use crate::node::serve::*;
    use crate::node::store::tests::{temp_dir, temp_dirs};
    use crate::prawns::tests::local_networks;

    fn server(dir: &Path, network: Arc<Network>) -> Server {
        Server {
            id: network.id,
            dir: dir.to_path_buf(),
            network,
            settings: settings(dkg::BATCH_SIZE),
            sessions: AtomicU32::new(0),
            announcing: Mutex::new(()),
            keygen_top: Mutex::new(()),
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
    fn a_directory_of_the_dealer_admits_a_sign_request_at_its_keys_and_no_bottom_ceremony() {
        let dirs = temp_dirs(3);
        // The dealer gives bottom tree 0 the next power of two of 3 keys.
        dealer::keygen(&dirs, 3, &mut StdRng::from_os_rng());
        let outcomes = local_networks(2, async |network, _| {
            let server = server(&dirs[network.id], network);
            let sign = |leaf| Session::Sign {
                leaf,
                quorum: vec![server.id, (server.id + 1) % 3],
                message: vec![3; 32],
            };
            let keygen_bottom = Session::KeygenBottom { bottom: 0, leaves: 1 };
            [sign(3), sign(4), sign(1 << 16), keygen_bottom].map(|request| server.session(&request).err())
        });
        let expected = [
            None,
            Some("leaf 4 has no key"),
            Some("no bottom tree 1, run dkg --bottom 1 first"),
            Some("the bottom tree index must be less than the count of the top keys"),
        ]
        .map(|error| error.map(String::from));
        assert_eq!(outcomes, vec![expected; 3]);
    }

    #[test]
    fn a_key_with_4_top_keys_and_1_key_of_bottom_tree_0_signs_at_leaf_0_and_refuses_a_request_with_no_key() {
        let (dirs, message, quorum) = (temp_dirs(3), [3; 32], vec![0, 1]);
        let outcomes = local_networks(2, async |network, _| {
            // The key ceremony makes the directory of the operator.
            let server = server(&dirs[network.id].join("sk"), network);
            let keygen_bottom = |bottom, leaves| Session::KeygenBottom { bottom, leaves };
            let sign = |leaf| Session::Sign {
                leaf,
                quorum: quorum.clone(),
                message: message.to_vec(),
            };
            let acknowledge = Session::Acknowledge {
                leaf: 0,
                message: message.to_vec(),
            };
            // Two first top requests at one operator run one after the other, so the second finds the key.
            let top = Session::KeygenTop { leaves: 4 };
            let (pk, second) = tokio::join!(server.run(1, &top), server.run(7, &top));
            assert_eq!(second, Err("the key exists".to_string()));
            let pk = pk.unwrap();
            server.run(2, &keygen_bottom(0, 1)).await.unwrap();
            server.run(3, &acknowledge).await.unwrap();
            let verifies = match quorum.contains(&server.id) {
                true => Some(wots::verify(&pk, &message, &server.run(4, &sign(0)).await.unwrap())),
                false => None,
            };
            let refused = [
                sign(1),
                sign(4 << 16),
                keygen_bottom(4, 1),
                keygen_bottom(0, 2),
                keygen_bottom(1, 3),
            ]
            .map(|request| server.session(&request).err().unwrap());
            // Operator 0 holds a lock of bottom tree 1 with 2 keys. So it votes for the abort of a ceremony with 1 key,
            // and the others keep no lock. Then it removes the lock, whose root no ceremony gave, and the ceremony with
            // 2 keys ends at each operator.
            if server.id == 0 {
                store::lock(&server.dir, 1, 2, &[7; 16]).unwrap();
            }
            let other_count = server.run(5, &keygen_bottom(1, 1)).await;
            let kept = fs::read(server.dir.join("mpc/lock1")).ok();
            let advice = [sign(1 << 16), sign((1 << 16) + 2)].map(|request| server.session(&request).err().unwrap());
            if server.id == 0 {
                fs::remove_file(server.dir.join("mpc/lock1")).unwrap();
            }
            let retry = server.run(6, &keygen_bottom(1, 2)).await.is_ok()
                && store::tree_file(&server.dir, 1).exists()
                && store::recorded(&server.dir, 1) == Ok(Some(2));
            // The file of the operator of a version that recorded no count has no last byte. Such seeds get only
            // full bottom trees.
            let operator = fs::read(server.dir.join("prawns/operator")).unwrap();
            fs::write(server.dir.join("prawns/operator"), &operator[..operator.len() - 1]).unwrap();
            let no_count =
                [keygen_bottom(2, 1), keygen_bottom(2, 1 << 16)].map(|request| server.session(&request).err());
            fs::write(server.dir.join("mpc/lock3"), []).unwrap();
            let incomplete = store::admit(&server.dir, 3, 1 << 16);
            (
                verifies,
                refused,
                other_count,
                (kept, advice),
                retry,
                (no_count, incomplete),
            )
        });
        let refused = [
            "leaf 1 has no key",
            "leaf 262144 has no key",
            "the bottom tree index must be less than the count of the top keys",
            "bottom tree 0 exists",
            "the leaves must be a power of two up to 65536",
        ]
        .map(String::from);
        let no_count = (
            [
                Some("a key that records no counts has only full bottom trees".to_string()),
                None,
            ],
            Err("bottom tree 3 has an incomplete lock".to_string()),
        );
        let (other_counts, rest): (Vec<_>, Vec<_>) = outcomes
            .into_iter()
            .map(|(verifies, refused, other_count, kept, retry, no_count)| {
                (other_count.unwrap_err(), (verifies, refused, kept, retry, no_count))
            })
            .unzip();
        // Operator 0 refuses the count. Each other operator stops at the abort vote that reaches it first.
        assert_eq!(
            other_counts[0],
            "bottom tree 1 must have the 2 keys of its earlier ceremony"
        );
        assert!(other_counts[1..].iter().all(|error| aborts(error)));
        // Only operator 0 holds a lock of bottom tree 1 before the retry.
        let known = (
            Some([&[2, 0, 0, 0][..], &[7; 16]].concat()),
            [
                "no bottom tree 1, run dkg --bottom 1 --leaves 2 first",
                "leaf 65538 has no key",
            ]
            .map(String::from),
        );
        let unknown = (
            None,
            ["no bottom tree 1, run dkg --bottom 1 first"; 2].map(String::from),
        );
        let expected = [(Some(true), known), (Some(true), unknown.clone()), (None, unknown)]
            .map(|(verifies, kept)| (verifies, refused.clone(), kept, true, no_count.clone()));
        assert_eq!(rest, expected);
    }

    #[test]
    fn a_session_keeps_its_fields_in_the_announcement() {
        let (quorum, message) = (vec![0, 2], vec![3; 32]);
        let sessions = [
            Session::KeygenTop { leaves: 4096 },
            Session::KeygenBottom { bottom: 7, leaves: 2 },
            Session::Sign {
                leaf: 9,
                quorum,
                message: message.clone(),
            },
            Session::Acknowledge { leaf: 9, message },
        ];
        let bytes = [
            vec![0, 0, 16, 0, 0],
            vec![1, 7, 0, 0, 0, 2, 0, 0, 0],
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
