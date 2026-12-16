//! This module runs an operator. An admin command starts a session, and the operator announces the
//! session to the other operators of the session.
//!
//! - An admin sign request first runs the agreement on `(leaf, message)` with all operators, and then the 2 signing
//!   rounds with the quorum. The note assumes this agreement by consensus.
//! - The PoC does the agreement with one exchange of acknowledgements. A signer signs only a message that `Q`
//!   operators acknowledged, and each operator acknowledges one message for each leaf. `Q = ⌊(n + t − 1)/2⌋ + 1` by
//!   default; [`ack_quorum`] checks another.
//! - The round ends as soon as `Q` acknowledgements of the pair are in. A silent or refusing operator costs liveness
//!   only: the round fails once all have answered without `Q`, or at the time limit.
//! - The default quorum of a request is this operator and the next `t − 1` operators that acknowledged.
//! - Without the agreement, two quorums that share only corrupt operators can sign two messages at one key. Two sets
//!   of `Q` acknowledgers share `2Q − n` operators, so the round stops a coalition of `2Q − n − 1`.
//! - The count follows the condition `t > (n + f)/2` of PRAWNS (ePrint 2026/2142), applied to the acknowledgements. The
//!   exchange is not in PRAWNS or in the leanSPHINCS prototype.
//! - An operator runs the acknowledgement session of a peer to its end before it takes the next announcement of that
//!   peer, so the signing session that follows finds the certificate.
//! - The key share comes from the `prawns` folder, where the DKG of this operator writes it, or from a keystore; the
//!   records of the agreement stay in a directory of their own, the operator directory for a `prawns` key.

use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU32, Ordering};
use std::sync::{Arc, RwLock};
use std::time::Duration;
use std::{fs, future};

use rand::SeedableRng;
use rand::rngs::StdRng;
use tokio::net::TcpListener;
use tokio::sync::Mutex;
use tokio::{task, time};
use tracing::{info, instrument, warn};

use crate::dkg::{self, Settings};
use crate::node::net::{self, Network};
use crate::node::store::{self, record};
use crate::prawns::{self, Group, Operator};
use crate::ranges::{MAX_RANGES, Ranges};
use crate::signer::KeyShare;
use crate::wots::{self, MAX_KEYS, MESSAGE_LEN, Message};

pub type Outcome = Result<Vec<u8>, String>;

/// How long a finished acknowledgement round keeps taking the late acknowledgements, before it drops its channel.
const LINGER: Duration = Duration::from_secs(30);

/// The default acknowledgement quorum `Q = ⌊(n + t − 1)/2⌋ + 1`: all `n` at 2-of-3 and 3-of-4, 4 of 5 at 3-of-5.
pub fn default_ack_quorum(n: usize, t: usize) -> usize {
    (n + t - 1) / 2 + 1
}

/// An acknowledgement quorum that [`ack_quorum`] accepts.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct AckQuorum {
    pub q: usize,
    /// The compromised operators that the cluster tolerates before a forgery: `min(t − 1, m, 2Q − n − 1)` with `m =
    /// ⌊(n − 1)/2⌋`, the bound of the MPC.
    pub tolerance: usize,
    /// The warning to log when the equivocation bound `2Q − n − 1` is below `t − 1`.
    pub warning: Option<String>,
}

/// The acknowledgement quorum of a `t`-of-`n` cluster, `q` or else the default, with the forgery tolerance that it
/// gives. It refuses a `q` outside `t..=n` or with `2q − n − 1 < 1`: at `0`, one corrupt operator that acknowledges
/// two messages lets two sets of honest acknowledgers certify both at one leaf.
pub fn ack_quorum(n: usize, t: usize, q: Option<usize>) -> Result<AckQuorum, String> {
    let q = q.unwrap_or_else(|| default_ack_quorum(n, t));
    if q < t || q > n {
        return Err(format!(
            "the acknowledgement quorum must be between t = {t} and n = {n}, not {q}"
        ));
    }
    // 2Q - n - 1 is the number of equivocating operators the quorum stops. At 0, one corrupt operator that
    // acknowledges two messages lets two quorums of honest operators certify both at one leaf, and two signatures at a
    // leaf make a forgery cheap, so a usable quorum stops at least one.
    if 2 * q < n + 2 {
        return Err(format!(
            "an acknowledgement quorum of {q} of {n} lets one corrupt operator get two messages certified at one leaf: \
             2Q - n - 1 must be at least 1"
        ));
    }
    let equivocation = 2 * q - n - 1;
    let tolerance = (t - 1).min((n - 1) / 2).min(equivocation);
    let warning = (equivocation < t - 1).then(|| {
        format!(
            "the acknowledgement quorum {q} of {n} stops only {equivocation} equivocating operators, below t - 1 = {}: \
             the cluster tolerates {tolerance} compromised operators before a forgery",
            t - 1
        )
    });
    Ok(AckQuorum { q, tolerance, warning })
}

/// The startup check of `serve`. With a key, the quorum, given or default, is checked against the key's `t`. With no
/// key yet, only a given `q` is checked, against the bounds that do not depend on `t` (`q <= n`, `2q − n − 1 >= 1`):
/// the default depends on `t`, so a placeholder `t` would refuse a default that the key ceremony accepts. The ceremony
/// checks the quorum, the default included, against the real `t`.
pub fn check_startup_ack_quorum(n: usize, t: Option<usize>, q: Option<usize>) -> Result<(), String> {
    match (t, q) {
        (Some(t), q) => check_ack_quorum(n, t, q).map(|_| ()),
        (None, Some(q)) => check_ack_quorum(n, 1, Some(q)).map(|_| ()),
        (None, None) => Ok(()),
    }
}

/// Checks the acknowledgement quorum and logs its warning, if any.
pub fn check_ack_quorum(n: usize, t: usize, q: Option<usize>) -> Result<usize, String> {
    let checked = ack_quorum(n, t, q)?;
    if let Some(warning) = &checked.warning {
        warn!("{warning}");
    }
    Ok(checked.q)
}

pub enum Session {
    Keygen {
        /// The leaves of the key.
        ranges: Ranges,
        /// The VRF tree covers slots `0..vrf_slots`; none at 0.
        vrf_slots: u32,
        /// The threshold of the new key, else the setting of each operator.
        threshold: Option<usize>,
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

    /// The bytes of the session: a kind byte, a 32-bit number and the rest.
    ///
    /// - A key ceremony of a power-of-two prefix has the kind 0 and the count of its leaves, as before the ranges. Any
    ///   other has the kind 1, the count `r` of its ranges, and after the VRF slots the `r` ranges of
    ///   [`Ranges::bytes`].
    /// - A threshold follows as one byte, so a session without one keeps its bytes.
    pub fn bytes(&self) -> Vec<u8> {
        let (kind, number, message) = match self {
            Session::Keygen {
                ranges,
                vrf_slots,
                threshold,
            } => {
                let threshold = threshold.map(|t| t as u8);
                let vrf_slots = &vrf_slots.to_le_bytes()[..];
                match ranges.power_of_two_prefix() {
                    Some(leaves) => (0, leaves, [vrf_slots, threshold.as_slice()].concat()),
                    None => {
                        let count = ranges.as_slice().len() as u32;
                        (1, count, [vrf_slots, &ranges.bytes(), threshold.as_slice()].concat())
                    }
                }
            }
            Session::Sign { leaf, quorum, message } => (2, *leaf, [members(quorum), message.clone()].concat()),
            Session::Acknowledge { leaf, message } => (3, *leaf, message.clone()),
        };
        [&[kind][..], &number.to_le_bytes(), &message].concat()
    }

    pub fn parse(bytes: &[u8]) -> Result<Session, String> {
        let malformed = || "a malformed session".to_string();
        let number = u32::from_le_bytes(bytes.get(1..5).ok_or_else(malformed)?.try_into().unwrap());
        Ok(match bytes[0] {
            0 => Session::Keygen {
                ranges: match number.is_power_of_two() {
                    true => Ranges::prefix(number)?,
                    false => return Err(format!("the leaves must be a power of two up to {MAX_KEYS}")),
                },
                vrf_slots: bytes.get(5..9).map_or(0, |b| u32::from_le_bytes(b.try_into().unwrap())),
                threshold: bytes.get(9).map(|&t| t as usize),
            },
            1 => {
                let ranges = (number as usize).checked_mul(8).filter(|&size| size <= 8 * MAX_RANGES);
                let end = ranges.ok_or_else(malformed)? + 9;
                Session::Keygen {
                    ranges: Ranges::parse(bytes.get(9..end).ok_or_else(malformed)?)?,
                    vrf_slots: u32::from_le_bytes(bytes.get(5..9).ok_or_else(malformed)?.try_into().unwrap()),
                    threshold: bytes.get(end).map(|&t| t as usize),
                }
            }
            2 => {
                let (quorum, message) = parse_members(&bytes[5..]).ok_or_else(malformed)?;
                Session::Sign {
                    leaf: number,
                    quorum,
                    message: message.to_vec(),
                }
            }
            3 => Session::Acknowledge {
                leaf: number,
                message: bytes[5..].to_vec(),
            },
            _ => return Err(malformed()),
        })
    }
}

fn members(ids: &[usize]) -> Vec<u8> {
    [vec![ids.len() as u8], ids.iter().map(|&j| j as u8).collect()].concat()
}

fn parse_members(bytes: &[u8]) -> Option<(Vec<usize>, &[u8])> {
    let count = *bytes.first()? as usize;
    let ids = bytes.get(1..1 + count)?.iter().map(|&j| j as usize).collect();
    Some((ids, &bytes[1 + count..]))
}

/// The state of one operator: its key share once it has one, the directory of its records, and its channels.
pub(crate) struct Server {
    pub(crate) id: usize,
    pub(crate) network: Arc<Network>,
    key: RwLock<Option<Arc<KeyShare>>>,
    /// The directory of the acknowledgements and certificates.
    pub(crate) records: PathBuf,
    /// The operator directory, where a key ceremony writes the `prawns` folder, with its settings. None for a key from
    /// a keystore.
    keygen: Option<(PathBuf, Settings)>,
    /// The time that a signing, or a session of a peer other than a key ceremony, can take.
    pub(crate) timeout: Duration,
    /// The acknowledgement quorum that the operator sets, else the default of the key.
    ack_quorum: Option<usize>,
    sessions: AtomicU32,
    announcing: Mutex<()>,
    /// The lock of the key generation, from the check of the key to the write of its files.
    keygen_lock: Mutex<()>,
}

impl Server {
    pub(crate) fn new(
        network: Arc<Network>,
        key: Option<KeyShare>,
        records: PathBuf,
        keygen: Option<(PathBuf, Settings)>,
        timeout: Duration,
        ack_quorum: Option<usize>,
    ) -> Server {
        Server {
            id: network.id,
            network,
            key: RwLock::new(key.map(Arc::new)),
            records,
            keygen,
            timeout,
            ack_quorum,
            // A random start, so the sessions of a restarted operator do not reuse the tags of its last run.
            sessions: AtomicU32::new(rand::random()),
            announcing: Mutex::new(()),
            keygen_lock: Mutex::new(()),
        }
    }

    pub(crate) fn key(&self) -> Result<Arc<KeyShare>, String> {
        let key = self.key.read().unwrap().clone();
        key.ok_or_else(|| "no key, run dkg first".into())
    }

    /// The acknowledgement quorum of the key. An operator with no key yet needs all `n`.
    fn quorum_of_acks(&self) -> Result<usize, String> {
        match self.key.read().unwrap().clone() {
            Some(key) => ack_quorum(self.network.n, key.threshold(), self.ack_quorum).map(|checked| checked.q),
            None => Ok(self.network.n),
        }
    }

    /// Starts the session of an admin request, and fails a signing after its time limit.
    pub(crate) async fn start(&self, request: &Session) -> Outcome {
        let session = self.session(request)?;
        match session {
            Session::Keygen { .. } => self.flow(&session).await,
            _ => time::timeout(self.timeout, self.flow(&session))
                .await
                .map_err(|_| self.timed_out())?,
        }
    }

    /// Announces and runs a checked session, a sign session after its acknowledgement session. A sign session with no
    /// quorum takes this operator and the next `t − 1` operators that acknowledged.
    pub(crate) async fn flow(&self, session: &Session) -> Outcome {
        let Session::Sign { leaf, quorum, message } = session else {
            return self.announce(session).await;
        };
        let acknowledge = Session::Acknowledge {
            leaf: *leaf,
            message: message.clone(),
        };
        let acknowledgers: Vec<usize> = self.announce(&acknowledge).await?.iter().map(|&j| j as usize).collect();
        let quorum = match quorum.is_empty() {
            true => self.live_quorum(&acknowledgers)?,
            false => quorum.clone(),
        };
        let sign = Session::Sign {
            leaf: *leaf,
            quorum,
            message: message.clone(),
        };
        self.announce(&sign).await
    }

    /// This operator and the next `t − 1` operators, in the cyclic order of their numbers, among the acknowledgers.
    fn live_quorum(&self, acknowledgers: &[usize]) -> Result<Vec<usize>, String> {
        let (n, t) = (self.network.n, self.key()?.threshold());
        let mut quorum: Vec<usize> = (0..n)
            .map(|k| (self.id + k) % n)
            .filter(|j| acknowledgers.contains(j))
            .take(t)
            .collect();
        if quorum.len() < t || !quorum.contains(&self.id) {
            return Err(format!(
                "{} operators acknowledge, a quorum needs {t}",
                acknowledgers.len()
            ));
        }
        quorum.sort();
        Ok(quorum)
    }

    pub(crate) fn timed_out(&self) -> String {
        format!("the signing takes more than {:?}", self.timeout)
    }

    async fn announce(&self, session: &Session) -> Outcome {
        // The top byte holds the operator number plus one. So for fewer than `2^24` sessions on
        // each operator, the session numbers of different operators differ and none is 0.
        let count = self.sessions.fetch_add(1, Ordering::Relaxed) & 0xff_ffff;
        let session_id = (self.id as u32 + 1) << 24 | count;
        let announcement = net::pack(&[&session_id.to_le_bytes()[..], &session.bytes()].concat());
        // The lock gives all peers the announcements of this operator in one order. Else two
        // acknowledgement sessions can wait for each other.
        let sending = self.announcing.lock().await;
        for j in session.participants(self.network.n) {
            if j != self.id {
                self.network.try_send(j, 0, announcement.clone());
            }
        }
        drop(sending);
        self.run(session_id, session).await
    }

    /// The checked session of an admin request, or the reason to refuse it. A sign request with no quorum keeps none,
    /// and [`Server::flow`] chooses it among the operators that acknowledge.
    pub(crate) fn session(&self, request: &Session) -> Result<Session, String> {
        let key = self.key.read().unwrap().clone();
        match *request {
            Session::Keygen { .. } if key.is_some() => Err("the key exists".into()),
            Session::Keygen { .. } if self.keygen.is_none() => Err("this operator has no key directory".into()),
            Session::Keygen { threshold, .. } if self.keygen_threshold(threshold).is_err() => {
                Err(self.keygen_threshold(threshold).unwrap_err())
            }
            Session::Keygen {
                ref ranges,
                vrf_slots,
                threshold,
            } => {
                ack_quorum(self.network.n, self.keygen_threshold(threshold)?, self.ack_quorum)?;
                Ok(Session::Keygen {
                    ranges: ranges.clone(),
                    vrf_slots,
                    threshold,
                })
            }
            Session::Acknowledge { .. } => Err("an admin request is a dkg or a sign request".into()),
            Session::Sign {
                leaf,
                ref quorum,
                ref message,
            } => {
                let key = key.ok_or("no key, run dkg first")?;
                if message.len() != MESSAGE_LEN {
                    return Err(MESSAGE_SIZE.into());
                }
                if !key.covers(leaf) {
                    return Err(format!("leaf {leaf} has no key"));
                }
                key.check_spare(leaf)?;
                let (n, t) = (self.network.n, key.threshold());
                ack_quorum(n, t, self.ack_quorum)?;
                if quorum.is_empty() {
                    return Ok(Session::Sign {
                        leaf,
                        quorum: vec![],
                        message: message.clone(),
                    });
                }
                let mut quorum = quorum.clone();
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
        }
    }

    /// The threshold of a key ceremony from the threshold of the request and the setting of this operator, and the
    /// shape check. A request cannot change a threshold that the operator sets.
    fn keygen_threshold(&self, threshold: Option<usize>) -> Result<usize, String> {
        let setting = self.keygen.as_ref().and_then(|(_, settings)| settings.threshold);
        let n = self.network.n;
        if let (Some(requested), Some(set)) = (threshold, setting)
            && requested != set
        {
            return Err(format!("this operator runs a threshold of {set}, not {requested}"));
        }
        let t = threshold.or(setting).map_or_else(|| Group::default_threshold(n), Ok)?;
        Group::shape(n, t).map(|group| group.t)
    }

    pub(crate) async fn run(&self, session_id: u32, session: &Session) -> Outcome {
        let network = self.network.session(session_id);
        match session {
            Session::Keygen {
                ranges,
                vrf_slots,
                threshold,
            } => {
                let Some((dir, settings)) = &self.keygen else {
                    return Err("this operator has no key directory".into());
                };
                let t = self.keygen_threshold(*threshold)?;
                // Before the ceremony: a peer with a quorum that does not fit the new key takes no part in it.
                check_ack_quorum(self.network.n, t, self.ack_quorum)?;
                let settings = &Settings {
                    threshold: Some(t),
                    ..*settings
                };
                let _writing = self.keygen_lock.lock().await;
                if store::key_exists(dir) {
                    return Err("the key exists".into());
                }
                let rng = &mut StdRng::from_os_rng();
                let reply = dkg::keygen(dir, &network, ranges, *vrf_slots, settings, rng).await?;
                *self.key.write().unwrap() = Some(Arc::new(KeyShare::from_prawns(dir)?));
                Ok(reply)
            }
            Session::Sign { leaf, quorum, message } => {
                let key = self.key()?;
                if quorum.len() != key.threshold() {
                    return Err(format!("the quorum must be {} operators", key.threshold()));
                }
                sign(&key, &self.records, &network, *leaf, quorum, message).await
            }
            Session::Acknowledge { leaf, message } => {
                let q = self.quorum_of_acks()?;
                // An operator with a key refuses a leaf that it does not cover, with an empty acknowledgement.
                let key = self.key.read().unwrap().clone();
                let refusal = key.and_then(|key| match key.covers(*leaf) {
                    false => Some(format!("leaf {leaf} has no key")),
                    true => key.check_spare(*leaf).err(),
                });
                let acknowledgers = acknowledgers_unless(&self.records, &network, *leaf, message, q, refusal).await?;
                Ok(acknowledgers.iter().map(|&j| j as u8).collect())
            }
        }
    }
}

/// Runs the sessions that the peers announce, in tasks of the current runtime. A session other than a key ceremony
/// fails after the time limit of a signing.
pub(crate) fn listen(server: &Arc<Server>) {
    for j in (0..server.network.n).filter(|&j| j != server.id) {
        let mut announcements = server.network.receiver(j, 0);
        let server = server.clone();
        tokio::spawn(async move {
            while let Some(words) = announcements.recv().await {
                let announcement = net::unpack(&words);
                let session = announcement.get(4..).ok_or("a short announcement".to_string());
                let Ok(session) = session.and_then(Session::parse) else {
                    info!("operator {j} announces a malformed session");
                    continue;
                };
                let session_id = u32::from_le_bytes(announcement[..4].try_into().unwrap());
                let acknowledgement = matches!(session, Session::Acknowledge { .. });
                let server = server.clone();
                let run = async move {
                    let outcome = match session {
                        Session::Keygen { .. } => server.run(session_id, &session).await,
                        _ => time::timeout(server.timeout, server.run(session_id, &session))
                            .await
                            .unwrap_or_else(|_| Err(server.timed_out())),
                    };
                    if let Err(error) = outcome {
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
}

/// Where the key share of an operator comes from.
pub enum KeySource {
    /// The operator directory: its `prawns` folder holds the key share, or a key ceremony writes it there. The records
    /// stay in the directory too.
    Dir(PathBuf),
    /// A key share from a keystore and its cache, with the directory of its records.
    Keystore { key: Box<KeyShare>, records: PathBuf },
}

pub async fn serve(
    address: &str,
    admin: Option<&str>,
    peers: Vec<String>,
    source: KeySource,
    settings: Settings,
    timeout: Duration,
    ack_quorum: Option<usize>,
) {
    let mut addresses = [peers, vec![address.to_string()]].concat();
    // Each operator takes the rank of its address among all addresses, in string order, as its
    // number.
    addresses.sort();
    let (id, n) = (addresses.iter().position(|a| a == address).unwrap(), addresses.len());
    let (key, records, keygen) = match source {
        KeySource::Dir(dir) => {
            if Operator::exists(&dir) {
                assert_eq!(Operator::load(&dir).1.id, id, "the key belongs to another operator");
            }
            let key = store::key_exists(&dir).then(|| KeyShare::from_prawns(&dir).unwrap());
            (key, dir.clone(), Some((dir, settings)))
        }
        KeySource::Keystore { key, records } => {
            assert_eq!(key.id(), id, "the key belongs to another operator");
            assert_eq!(key.operators(), n, "the key has another count of operators");
            create_records(&records).unwrap();
            (Some(*key), records, None)
        }
    };
    let listener = std::net::TcpListener::bind(address).unwrap();
    let network = task::spawn_blocking(move || net::connect(id, listener, addresses))
        .await
        .unwrap();
    check_startup_ack_quorum(n, key.as_ref().map(|key| key.threshold()), ack_quorum)
        .unwrap_or_else(|error| panic!("{error}"));
    let server = Arc::new(Server::new(network, key, records, keygen, timeout, ack_quorum));
    listen(&server);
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
            let reply = match async { server.start(&request?).await }.await {
                Ok(bytes) => [vec![0], bytes].concat(),
                Err(error) => [vec![1], error.into_bytes()].concat(),
            };
            net::write_frame(&mut stream, &reply).await;
        });
    }
}

/// Makes the directory of the records, readable only by its owner, if necessary. Each directory that it makes is
/// durable before it returns: on Linux a new name is durable once its parent directory is synced, and a record in a
/// directory whose own name a crash loses would be lost with it.
pub fn create_records(dir: &Path) -> std::io::Result<()> {
    use std::os::unix::fs::DirBuilderExt;
    let missing: Vec<&Path> = dir
        .ancestors()
        .take_while(|ancestor| !ancestor.as_os_str().is_empty() && !ancestor.exists())
        .collect();
    fs::DirBuilder::new().recursive(true).mode(0o700).create(dir)?;
    for created in missing {
        let parent = created.parent().filter(|parent| !parent.as_os_str().is_empty());
        fs::File::open(parent.unwrap_or(Path::new(".")))?.sync_all()?;
    }
    Ok(())
}

/// The refusal of a message of another size than [`MESSAGE_LEN`].
const MESSAGE_SIZE: &str = "the message must be 40 bytes";

/// Signs `(leaf, message)` with the quorum, once `records` holds the certificate of the pair, and checks the signature
/// with the upstream verifier.
#[instrument(skip_all, fields(leaf = leaf))]
pub async fn sign(
    key: &KeyShare,
    records: &Path,
    network: &Arc<Network>,
    leaf: u32,
    quorum: &[usize],
    message: &[u8],
) -> Outcome {
    certified(records, leaf, message)?;
    let message: &Message = message.try_into().map_err(|_| MESSAGE_SIZE)?;
    if !key.covers(leaf) {
        return Err(format!("leaf {leaf} has no key"));
    }
    key.check_spare(leaf)?;
    let commitment = key.tree.commitment(leaf).expect("the networked signer holds the cache");
    let (cpk, path) = (key.tree.cpk(leaf), key.tree.path(leaf));
    let mut channel = network.channel_among(quorum);
    let wots = prawns::sign(
        &mut channel,
        &key.group,
        &key.operator,
        quorum,
        leaf,
        message,
        (&cpk, &commitment, &wots::pk_root(&key.public_key())),
    )
    .await?;
    // The layout of a leanXMSS signature: the leaf index, the randomizer, the chain values and the path.
    let signature = [&leaf.to_le_bytes()[..], &wots, &path].concat();
    match wots::verify(&key.public_key(), message, &signature) {
        true => Ok(signature),
        false => Err("the signature does not verify".into()),
    }
}

/// The exchange of acknowledgements, as [`acknowledgers`], with an empty reply.
pub async fn acknowledge(dir: &Path, network: &Arc<Network>, leaf: u32, message: &[u8], q: usize) -> Outcome {
    acknowledgers(dir, network, leaf, message, q).await.map(|_| vec![])
}

/// The exchange of acknowledgements. It certifies `(leaf, message)` when `q` operators, this one included, acknowledge
/// exactly this pair, and gives those operators.
///
/// - The round ends at the `q`-th matching acknowledgement. It fails once all operators have answered without `q`; a
///   silent operator leaves it to the time limit of the caller.
/// - Two sets of `q` acknowledgers share `2q − n` operators, and an honest operator acknowledges one message at a leaf.
///   So two messages at one leaf need `2q − n` corrupt operators, as [`ack_quorum`] states.
/// - The default `q = 4` at 3-of-4 stops a coalition of `t − 1 = 2`, the bound against a coalition that corrupts after
///   the DKG erased its MPC keys. `q = 3` there stops only 1.
#[instrument(skip_all, fields(leaf = leaf))]
pub async fn acknowledgers(
    dir: &Path,
    network: &Arc<Network>,
    leaf: u32,
    message: &[u8],
    q: usize,
) -> Result<Vec<usize>, String> {
    acknowledgers_unless(dir, network, leaf, message, q, None).await
}

/// As [`acknowledgers`], with an empty acknowledgement and no record if `refusal` has a reason.
async fn acknowledgers_unless(
    dir: &Path,
    network: &Arc<Network>,
    leaf: u32,
    message: &[u8],
    q: usize,
    refusal: Option<String>,
) -> Result<Vec<usize>, String> {
    let (n, id) = (network.n, network.id);
    let own = match (refusal, message.len()) {
        (Some(reason), _) => Err(reason),
        (None, MESSAGE_LEN) => record(dir, &format!("acknowledgement{leaf}"), message),
        _ => Err(MESSAGE_SIZE.into()),
    };
    // An operator that refuses still sends an empty acknowledgement, so the others can count the rest, and then stops.
    let pair = [&leaf.to_le_bytes()[..], message].concat();
    let acknowledgement = match own {
        Ok(()) => pair.clone(),
        Err(_) => vec![],
    };
    let matching = |received: &[Option<Vec<u8>>]| {
        (0..n)
            .filter(|&j| j == id || received[j].as_deref() == Some(&pair[..]))
            .collect::<Vec<usize>>()
    };
    let mut channel = network.channel();
    let (received, _, waiting) = channel
        .gather_bytes(vec![acknowledgement; n], |received| {
            own.is_err() || matching(received).len() >= q
        })
        .await;
    if waiting.contains(&true) {
        tokio::spawn(channel.drain(waiting, LINGER));
    }
    own?;
    let acknowledgers = matching(&received);
    if acknowledgers.len() < q {
        return Err(format!(
            "{} of the {q} needed operators acknowledge",
            acknowledgers.len()
        ));
    }
    record(dir, &format!("certificate{leaf}"), message)?;
    Ok(acknowledgers)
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

/// Whether the acknowledgement of this operator at `leaf` holds another message, so it refuses `message` there.
pub fn acknowledged_other(dir: &Path, leaf: u32, message: &[u8]) -> bool {
    fs::read(dir.join(format!("acknowledgement{leaf}"))).is_ok_and(|bytes| bytes != message)
}

#[cfg(test)]
mod tests {
    use std::sync::Barrier;
    use std::thread;

    use crate::dealer;
    use crate::dkg::tests::settings;
    use crate::node::serve::*;
    use crate::node::store::tests::{temp_dir, temp_dirs};
    use crate::prawns::tests::{local_networks, memory_group, networks};

    fn server(dir: &Path, network: Arc<Network>) -> Server {
        let key = KeyShare::from_prawns(dir).ok();
        let keygen = Some((dir.to_path_buf(), settings(dkg::BATCH_SIZE)));
        Server::new(network, key, dir.to_path_buf(), keygen, Duration::from_secs(600), None)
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
        dealer::keygen(&dirs, 16, &mut StdRng::from_os_rng());
        let outcomes = local_networks(2, async |network, _| {
            let dir = &dirs[network.id];
            let first = acknowledge(dir, &network, 7, &[1; MESSAGE_LEN], 3).await;
            let second = acknowledge(dir, &network, 7, &[2; MESSAGE_LEN], 3).await;
            // Leaf 9 has no record, so the signer refuses before it opens a channel.
            let key = KeyShare::from_prawns(dir).unwrap();
            let signature = sign(&key, dir, &network, 9, &[0, 1], &[1; MESSAGE_LEN]).await;
            let short = (acknowledge(dir, &network, 8, &[], 3).await, certified(dir, 8, &[]));
            (first, second, certified(dir, 7, &[2; MESSAGE_LEN]), signature, short)
        });
        let short = (Err("the message must be 40 bytes".to_string()), uncertified(8));
        let expected = (Ok(vec![]), refused(), uncertified(7), uncertified(9), short);
        assert_eq!(outcomes, vec![expected; 3]);
    }

    #[test]
    fn a_certificate_counts_only_with_an_acknowledgement_of_the_same_message() {
        let dir = temp_dir();
        record(&dir, "certificate7", &[2; MESSAGE_LEN]).unwrap();
        let alone = certified(&dir, 7, &[2; MESSAGE_LEN]);
        record(&dir, "acknowledgement7", &[1; MESSAGE_LEN]).unwrap();
        let outcomes = [
            alone,
            certified(&dir, 7, &[1; MESSAGE_LEN]),
            certified(&dir, 7, &[2; MESSAGE_LEN]),
        ];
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
                    record(dir, "acknowledgement7", &[2; MESSAGE_LEN]).unwrap();
                }
                (
                    acknowledge(dir, &network, 7, &[1; MESSAGE_LEN], 4).await,
                    certified(dir, 7, &[1; MESSAGE_LEN]),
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
    fn an_ack_quorum_must_stop_one_equivocating_operator_and_warns_below_the_threshold_bound() {
        let checked = |n, t, q| ack_quorum(n, t, q).map(|c| (c.q, c.tolerance, c.warning.is_some()));
        assert_eq!(checked(3, 2, None), Ok((3, 1, false)));
        assert_eq!(checked(5, 3, None), Ok((4, 2, false)));
        assert_eq!(checked(4, 3, None), Ok((4, 1, false)));
        assert_eq!(checked(4, 2, None), Ok((3, 1, false)));
        assert_eq!(checked(4, 3, Some(3)), Ok((3, 1, true)));
        let zero = |q, n| {
            Err(format!(
                "an acknowledgement quorum of {q} of {n} lets one corrupt operator get two messages certified at one leaf: \
                 2Q - n - 1 must be at least 1"
            ))
        };
        assert_eq!(checked(5, 3, Some(3)), zero(3, 5));
        let bounds = |q| {
            Err(format!(
                "the acknowledgement quorum must be between t = 3 and n = 5, not {q}"
            ))
        };
        assert_eq!(checked(5, 3, Some(2)), bounds(2));
        assert_eq!(checked(5, 3, Some(6)), bounds(6));
        assert_eq!(checked(6, 3, Some(3)), zero(3, 6));
        let warning = ack_quorum(4, 3, Some(3)).unwrap().warning.unwrap();
        assert!(
            warning.contains("stops only 1 equivocating operators, below t - 1 = 2"),
            "{warning}"
        );
        assert!(warning.contains("tolerates 1 compromised operators"), "{warning}");
    }

    /// The messages that the honest operators certify at leaf 7, with `q` acknowledgements at `n` operators, when the
    /// honest operator `j` acknowledges message `split >> j & 1` and the last operator is corrupt: it acknowledges to
    /// each honest operator the message of that operator.
    fn certified_under_equivocation(n: usize, t: usize, q: usize, split: usize) -> Vec<u8> {
        let dirs = temp_dirs(n);
        let message = |j: usize| [(split >> j & 1) as u8 + 1; MESSAGE_LEN];
        let outcomes = memory_group(&Group::with_shape(n, t), async |network, _| {
            let id = network.id;
            if id == n - 1 {
                let channel = network.channel();
                let pairs = (0..n).map(|j| net::pack(&[&7u32.to_le_bytes()[..], &message(j)].concat()));
                channel.send(pairs.collect());
                return None;
            }
            let dir = &dirs[id];
            acknowledgers(dir, &network, 7, &message(id), q).await.ok()?;
            certified(dir, 7, &message(id)).ok().map(|()| message(id)[0])
        });
        let mut messages: Vec<u8> = outcomes.into_iter().flatten().collect();
        messages.sort();
        messages.dedup();
        messages
    }

    #[test]
    fn with_2q_minus_n_minus_1_at_1_one_equivocating_operator_cannot_certify_two_messages_at_a_leaf() {
        // 3-of-4 with Q = 3: two sets of 3 acknowledgers share 2 operators, so one of them is honest.
        for split in 0..1 << 3 {
            let messages = certified_under_equivocation(4, 3, 3, split);
            assert!(messages.len() <= 1, "split {split:03b}: {messages:?}");
        }
    }

    #[test]
    fn an_operator_with_no_key_starts_with_the_default_quorum_at_any_n() {
        for n in 2..=9 {
            assert_eq!(check_startup_ack_quorum(n, None, None), Ok(()), "n = {n}");
        }
        // Before a key, a given quorum is checked against the bounds that do not depend on t.
        assert!(check_startup_ack_quorum(5, None, Some(3)).is_err());
        assert!(check_startup_ack_quorum(5, None, Some(6)).is_err());
        assert_eq!(check_startup_ack_quorum(5, None, Some(4)), Ok(()));
        // With a key, the default is checked against its t.
        assert_eq!(check_startup_ack_quorum(3, Some(2), None), Ok(()));
        assert_eq!(check_startup_ack_quorum(5, Some(3), None), Ok(()));
        assert_eq!(check_startup_ack_quorum(4, Some(3), None), Ok(()));
    }

    #[test]
    fn with_2q_minus_n_minus_1_at_0_one_equivocating_operator_certifies_two_messages_so_the_bound_is_tight() {
        // 3-of-5 with Q = 3: the sets {0, 1, 4} and {2, 3, 4} share only the corrupt operator 4. This is why
        // `ack_quorum` refuses this Q.
        assert_eq!(certified_under_equivocation(5, 3, 3, 0b1100), vec![1, 2]);
        // At the default Q = 4 the same split certifies nothing.
        assert_eq!(certified_under_equivocation(5, 3, 4, 0b1100), Vec::<u8>::new());
    }

    #[test]
    fn one_message_at_two_leaves_gets_no_certificate() {
        let dirs = temp_dirs(3);
        let outcomes = local_networks(2, async |network, _| {
            let (dir, leaf) = (&dirs[network.id], if network.id == 0 { 8 } else { 7 });
            (
                acknowledge(dir, &network, leaf, &[1; MESSAGE_LEN], 3).await,
                certified(dir, leaf, &[1; MESSAGE_LEN]),
            )
        });
        let short = |count| Err(format!("{count} of the 3 needed operators acknowledge"));
        let expected = [vec![(short(1), uncertified(8))], vec![(short(2), uncertified(7)); 2]];
        assert_eq!(outcomes, expected.concat());
    }

    /// An operator with a key of two ranges refuses to acknowledge a leaf in the gap between them, as an announced
    /// session would ask, and records nothing there; it acknowledges a leaf of a range.
    #[test]
    fn an_acknowledgement_at_a_leaf_in_a_gap_is_refused_and_not_recorded() {
        let dirs = temp_dirs(3);
        let ranges = Ranges::new(vec![(0, 1), (1 << 20, (1 << 20) + 1)]).unwrap();
        dealer::keygen_ranges(&dirs, &ranges, &mut StdRng::from_os_rng());
        let outcomes = local_networks(2, async |network, _| {
            let server = server(&dirs[network.id], network);
            let acknowledge = |leaf| Session::Acknowledge {
                leaf,
                message: vec![3; MESSAGE_LEN],
            };
            let gap = server.run(1, &acknowledge(2)).await;
            let covered = server.run(2, &acknowledge(1 << 20)).await.map(|_| ());
            (gap, covered, server.records.join("acknowledgement2").exists())
        });
        assert!(
            outcomes
                .iter()
                .all(|outcome| *outcome == (Err("leaf 2 has no key".into()), Ok(()), false))
        );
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
                message: vec![3; MESSAGE_LEN],
            };
            [
                sign(3),
                sign(4),
                sign(1 << 16),
                Session::Keygen {
                    ranges: Ranges::prefix(1).unwrap(),
                    vrf_slots: 0,
                    threshold: None,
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
        let key = lean_vrf::VrfKey::pruned(*seed, 0..=63).unwrap();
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
                        ranges: Ranges::prefix(8).unwrap(),
                        vrf_slots: 64,
                        threshold: None,
                    },
                )
                .await
                .unwrap();
            let pk = reply[..wots::PUB_KEY_SIZE].to_vec();
            check_vrf(&server.records, &reply[wots::PUB_KEY_SIZE..]);
            let (_, operator) = Operator::load(&server.records);
            assert_eq!(
                (pk.len(), &pk[wots::N..]),
                (lean_xmss::PUB_KEY_SIZE, &operator.public_parameter[..])
            );
            let public_key = lean_xmss::LeanXmssPublicKey::from_bytes(pk.as_slice().try_into().unwrap());
            let mut signatures = vec![];
            for (k, &leaf) in (2..).step_by(2).zip(&leaves) {
                let message = [leaf as u8 + 1; MESSAGE_LEN];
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
                assert!(!lean_xmss::verify(&public_key, &[0; MESSAGE_LEN], &signature));
                signatures.push(bytes);
            }
            let again = Session::Acknowledge {
                leaf: 0,
                message: vec![9; MESSAGE_LEN],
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
        let (dirs, message, quorum) = (temp_dirs(3), [3; MESSAGE_LEN], vec![0, 1]);
        let outcomes = local_networks(2, async |network, _| {
            // The key ceremony makes the directory of the operator.
            let server = server(&dirs[network.id].join("sk"), network);
            let sign = |leaf| Session::Sign {
                leaf,
                quorum: quorum.clone(),
                message: message.to_vec(),
            };
            let no_key = [sign(0)].map(|request| server.session(&request).err().unwrap());
            let acknowledge = Session::Acknowledge {
                leaf: 0,
                message: message.to_vec(),
            };
            // Two first requests at one operator run one after the other, so the second finds the key.
            let keygen = Session::Keygen {
                ranges: Ranges::prefix(4).unwrap(),
                vrf_slots: 0,
                threshold: None,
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
        let no_key = ["no key, run dkg first"].map(String::from);
        let refused = ["leaf 4 has no key", "the key exists"].map(String::from);
        let expected = [Some(true), Some(true), None].map(|verifies| (no_key.clone(), verifies, refused.clone()));
        assert_eq!(outcomes, expected);
    }

    #[test]
    fn a_ceremony_of_4_operators_needs_a_threshold_of_a_supported_shape() {
        let dirs = temp_dirs(4);
        let outcomes = memory_group(&Group::with_shape(4, 3), async |network, _| {
            let server = server(&dirs[network.id], network);
            let request = |threshold| Session::Keygen {
                ranges: Ranges::prefix(4).unwrap(),
                vrf_slots: 0,
                threshold,
            };
            [None, Some(4), Some(1), Some(2), Some(3)].map(|t| server.session(&request(t)).err())
        });
        let shapes = Some("the DKG supports t-of-4 only for t in 2..=3 at n = 4".to_string());
        let refused = |t: usize| shapes.as_ref().map(|error| error.replace("t-of", &format!("{t}-of")));
        let expected = [
            Some("4 operators need an explicit threshold".to_string()),
            refused(4),
            refused(1),
            None,
            None,
        ];
        assert!(outcomes.iter().all(|outcome| *outcome == expected), "{outcomes:?}");
    }

    #[test]
    fn a_session_keeps_its_fields_in_the_announcement() {
        let (quorum, message) = (vec![0, 2], vec![3; MESSAGE_LEN]);
        let sessions = [
            Session::Keygen {
                ranges: Ranges::prefix(4096).unwrap(),
                vrf_slots: 0,
                threshold: None,
            },
            Session::Sign {
                leaf: 9,
                quorum,
                message: message.clone(),
            },
            Session::Acknowledge { leaf: 9, message },
            Session::Keygen {
                ranges: Ranges::prefix(8).unwrap(),
                vrf_slots: 2,
                threshold: Some(3),
            },
            Session::Keygen {
                ranges: Ranges::new(vec![(0, 7), (1 << 30, (1 << 30) + 1)]).unwrap(),
                vrf_slots: 2,
                threshold: Some(3),
            },
            Session::Keygen {
                ranges: Ranges::prefix(3).unwrap(),
                vrf_slots: 0,
                threshold: None,
            },
        ];
        let bytes = [
            vec![0, 0, 16, 0, 0, 0, 0, 0, 0],
            [&[2, 9, 0, 0, 0, 2, 0, 2][..], &[3; MESSAGE_LEN]].concat(),
            [&[3, 9, 0, 0, 0][..], &[3; MESSAGE_LEN]].concat(),
            vec![0, 8, 0, 0, 0, 2, 0, 0, 0, 3],
            vec![
                1, 2, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 64, 1, 0, 0, 64, 3,
            ],
            vec![1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0],
        ];
        for (session, bytes) in sessions.iter().zip(bytes) {
            assert_eq!(session.bytes(), bytes);
            assert_eq!(Session::parse(&bytes).unwrap().bytes(), bytes);
        }
        // A prefix that is not a power of two under the kind 0, ranges that are not canonical, or a short list.
        assert!(Session::parse(&[0, 3, 0, 0, 0, 0, 0, 0, 0]).is_err());
        assert!(
            Session::parse(&[
                1, 2, 0, 0, 0, 0, 0, 0, 0, 9, 0, 0, 0, 9, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0
            ])
            .is_err()
        );
        assert!(Session::parse(&[1, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0]).is_err());
        assert!(Session::parse(&[1, 255, 255, 255, 255, 0, 0, 0, 0]).is_err());
    }

    #[test]
    fn of_two_concurrent_messages_at_a_leaf_exactly_one_is_acknowledged() {
        let dir = temp_dir();
        for leaf in 0..64 {
            let name = format!("acknowledgement{leaf}");
            let barrier = Barrier::new(2);
            let outcomes: Vec<_> = thread::scope(|s| {
                let handles: Vec<_> = [[1; MESSAGE_LEN], [2; MESSAGE_LEN]]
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
            let acknowledged: Vec<[u8; MESSAGE_LEN]> = outcomes.into_iter().flatten().collect();
            assert_eq!(acknowledged.len(), 1);
            for message in acknowledged {
                assert_eq!(fs::read(dir.join(&name)).unwrap(), message);
            }
        }
    }
}
