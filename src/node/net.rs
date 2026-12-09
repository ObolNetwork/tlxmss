//! This module implements tagged channels between the operators over TCP.
//!
//! - A frame is a tag and a length in words, and then the words.
//! - A read thread for each peer routes each frame to the channel of its tag, and a write thread for each peer sends
//!   the frames.
//! - A dropped channel sends an abort frame to its members, in place of the disconnection of the leanSPHINCS prototype.
//! - A receive on the channel then fails after the frames that arrived before the abort frame.
//! - The reader ignores an abort frame for a channel that it does not know yet.
//! - For benchmarks, `TLXMSS_UPLOAD_MBPS` and `TLXMSS_RTT_MS` emulate this operator's link: one upload rate shared by all
//!   its peers, and a one-way delay of half the RTT on each frame. Unset, frames go out as fast as TCP takes them.

use std::collections::HashMap;
use std::io::{BufReader, BufWriter, Read, Write};
use std::net::{TcpListener, TcpStream};
use std::sync::atomic::{AtomicU64, Ordering};
use std::sync::mpsc;
use std::sync::{Arc, Mutex};
use std::thread;
use std::time::{Duration, Instant};

use futures::future::{select_all, try_join_all};
use primitives::{cast_slice, cast_slice_mut};
use tokio::io::{AsyncRead, AsyncReadExt, AsyncWrite, AsyncWriteExt};
use tokio::sync::mpsc::{UnboundedReceiver, UnboundedSender, unbounded_channel};
use tracing::info;

const ABORT: u64 = 1 << 63;
const _: () = assert!(cfg!(target_endian = "little"));

/// The sender that the read thread uses, and the receiver until a channel takes it.
type Route = (UnboundedSender<Vec<u64>>, Option<UnboundedReceiver<Vec<u64>>>);
type Frame = (u64, Vec<u64>);

/// An emulated uplink: the time at which the link is free again, its rate, and the one-way delay.
struct Link {
    free_at: Mutex<Instant>,
    nanos_per_byte: f64,
    delay: Duration,
}

impl Link {
    fn from_env() -> Option<Arc<Link>> {
        let var = |name: &str| {
            std::env::var(name)
                .ok()
                .and_then(|v| v.parse::<f64>().ok())
                .filter(|v| *v > 0.0)
        };
        let (mbps, rtt_ms) = (var("TLXMSS_UPLOAD_MBPS"), var("TLXMSS_RTT_MS"));
        if mbps.is_none() && rtt_ms.is_none() {
            return None;
        }
        info!("emulated link: upload {mbps:?} Mbps, RTT {rtt_ms:?} ms");
        Some(Arc::new(Link {
            free_at: Mutex::new(Instant::now()),
            nanos_per_byte: mbps.map_or(0.0, |m| 8e3 / m),
            delay: Duration::from_secs_f64(rtt_ms.unwrap_or(0.0) / 2e3),
        }))
    }

    /// Reserves the link for `bytes` and returns when they arrive at the peer.
    fn arrival(&self, bytes: usize) -> Instant {
        let mut free_at = self.free_at.lock().unwrap();
        let start = (*free_at).max(Instant::now());
        *free_at = start + Duration::from_nanos((bytes as f64 * self.nanos_per_byte) as u64);
        *free_at + self.delay
    }
}
type Routes = Arc<Mutex<Option<HashMap<u64, Route>>>>;

pub struct Network {
    pub id: usize,
    pub n: usize,
    session: u64,
    next: AtomicU64,
    writers: Vec<Option<Arc<dyn FrameSink>>>,
    routes: Vec<Routes>,
    pub sent: Arc<AtomicU64>,
    /// The progress of the key ceremonies on this network, for a host that reports it.
    pub progress: Arc<Progress>,
}

/// Counters of the tree ceremonies of a network, which only report: nothing in a ceremony reads them.
#[derive(Default)]
pub struct Progress {
    /// The chain and commitment batches that the ceremonies opened.
    pub batches_total: AtomicU64,
    /// The batches that ended with their check and their opening.
    pub batches_done: AtomicU64,
    /// The most rounds of a finished batch.
    pub rounds: AtomicU64,
}

/// Connects to all operators. Each operator dials the operators with lower numbers and accepts the
/// others.
pub fn connect(id: usize, listener: TcpListener, addresses: Vec<String>) -> Arc<Network> {
    let n = addresses.len();
    let mut streams: Vec<Option<TcpStream>> = (0..n).map(|_| None).collect();
    let connected = |count: usize| info!("connected to {count} of {} operators", n - 1);
    connected(0);
    for j in 0..id {
        let mut stream = loop {
            match TcpStream::connect(&addresses[j]) {
                Ok(stream) => break stream,
                Err(_) => thread::sleep(Duration::from_millis(100)),
            }
        };
        stream.write_all(&[id as u8]).unwrap();
        streams[j] = Some(stream);
        connected(j + 1);
    }
    for count in id + 1..n {
        let (mut stream, _) = listener.accept().unwrap();
        let mut peer = [0];
        stream.read_exact(&mut peer).unwrap();
        streams[peer[0] as usize] = Some(stream);
        connected(count);
    }
    let link = Link::from_env();
    let mut readers = Vec::new();
    let sinks = streams
        .into_iter()
        .enumerate()
        .map(|(j, stream)| {
            let stream = stream?;
            stream.set_nodelay(true).unwrap();
            readers.push((j, stream.try_clone().unwrap()));
            let (frames, queue) = unbounded_channel();
            let spawn = |name: &str| thread::Builder::new().name(format!("{name} {j}"));
            match link.clone() {
                None => spawn("write").spawn(move || write(stream, queue)).unwrap(),
                Some(link) => {
                    let (paced, timed) = mpsc::channel();
                    spawn("pace").spawn(move || pace(queue, &link, paced)).unwrap();
                    spawn("write").spawn(move || write_timed(stream, timed)).unwrap()
                }
            };
            Some(Arc::new(frames) as Arc<dyn FrameSink>)
        })
        .collect();
    let (network, inboxes) = Network::new(id, sinks);
    for (j, reader) in readers {
        let inbox = inboxes[j].clone().unwrap();
        let spawn = thread::Builder::new().name(format!("read {j}"));
        spawn.spawn(move || read(reader, inbox)).unwrap();
    }
    network
}

/// Where a transport puts the frames of one operator. A transport moves frames, a tag and its words, and keeps their
/// order for each peer; it does not look inside them.
pub trait FrameSink: Send + Sync {
    /// Queues one frame for the peer. False once the peer is gone.
    fn send(&self, tag: u64, words: Vec<u64>) -> bool;
}

impl FrameSink for UnboundedSender<Frame> {
    fn send(&self, tag: u64, words: Vec<u64>) -> bool {
        UnboundedSender::send(self, (tag, words)).is_ok()
    }
}

/// The receiving end for one peer. A transport calls [`Inbox::deliver`] for each frame from that peer, in order, and
/// [`Inbox::disconnect`] when the peer is gone.
#[derive(Clone)]
pub struct Inbox {
    routes: Routes,
}

impl Inbox {
    pub fn deliver(&self, tag: u64, words: Vec<u64>) {
        let mut routes = self.routes.lock().unwrap();
        let Some(routes) = routes.as_mut() else { return };
        if tag & ABORT == 0 {
            route(routes, tag).0.send(words).ok();
        } else if let Some(route) = routes.get_mut(&(tag & !ABORT)) {
            // The new sender drops the old one, so the receiver ends after the frames that it
            // already has. The reader drops later frames of the channel.
            route.0 = unbounded_channel().0;
        }
    }

    pub fn disconnect(&self) {
        self.routes.lock().unwrap().take();
    }
}

/// Operators that exchange frames in memory, one network each: for tests, and for a client that runs several
/// operators in one process.
pub fn memory(n: usize) -> Vec<Arc<Network>> {
    struct Sink(Inbox);
    impl FrameSink for Sink {
        fn send(&self, tag: u64, words: Vec<u64>) -> bool {
            self.0.deliver(tag, words);
            true
        }
    }
    // inboxes[i][j] receives at operator i the frames from operator j.
    let routes: Vec<Vec<Routes>> = (0..n)
        .map(|_| (0..n).map(|_| Arc::new(Mutex::new(Some(HashMap::new())))).collect())
        .collect();
    (0..n)
        .map(|i| {
            let sinks = (0..n)
                .map(|j| {
                    (j != i).then(|| {
                        Arc::new(Sink(Inbox {
                            routes: routes[j][i].clone(),
                        })) as Arc<dyn FrameSink>
                    })
                })
                .collect();
            Network::with_routes(i, sinks, routes[i].clone())
        })
        .collect()
}

fn read(stream: TcpStream, inbox: Inbox) {
    let mut reader = BufReader::with_capacity(1 << 16, stream);
    let mut header = [0; 2];
    while reader.read_exact(cast_slice_mut(&mut header)).is_ok() {
        let mut words = vec![0; header[1] as usize];
        if reader.read_exact(cast_slice_mut(&mut words)).is_err() {
            break;
        }
        inbox.deliver(header[0], words);
    }
    inbox.disconnect();
}

fn write(stream: TcpStream, mut queue: UnboundedReceiver<Frame>) {
    let mut writer = BufWriter::with_capacity(1 << 16, stream);
    while let Some(mut frame) = queue.blocking_recv() {
        loop {
            let header = [frame.0, frame.1.len() as u64];
            if writer.write_all(cast_slice(&header)).is_err() || writer.write_all(cast_slice(&frame.1)).is_err() {
                return;
            }
            match queue.try_recv() {
                Ok(next) => frame = next,
                Err(_) => break,
            }
        }
        if writer.flush().is_err() {
            return;
        }
    }
}

/// Stamps each frame with its arrival time on the emulated link, so frames queue on the shared uplink without
/// blocking the senders.
fn pace(mut queue: UnboundedReceiver<Frame>, link: &Link, paced: mpsc::Sender<(Instant, Frame)>) {
    while let Some(frame) = queue.blocking_recv() {
        let bytes = 16 + 8 * frame.1.len();
        if paced.send((link.arrival(bytes), frame)).is_err() {
            return;
        }
    }
}

/// Writes each frame at its arrival time. The times of one peer only increase, so a FIFO is enough.
fn write_timed(stream: TcpStream, timed: mpsc::Receiver<(Instant, Frame)>) {
    let mut writer = BufWriter::with_capacity(1 << 16, stream);
    while let Ok((mut at, mut frame)) = timed.recv() {
        loop {
            if let Some(wait) = at.checked_duration_since(Instant::now()) {
                if writer.flush().is_err() {
                    return;
                }
                thread::sleep(wait);
            }
            let header = [frame.0, frame.1.len() as u64];
            if writer.write_all(cast_slice(&header)).is_err() || writer.write_all(cast_slice(&frame.1)).is_err() {
                return;
            }
            match timed.try_recv() {
                Ok(next) => (at, frame) = next,
                Err(_) => break,
            }
        }
        if writer.flush().is_err() {
            return;
        }
    }
}

fn route(routes: &mut HashMap<u64, Route>, tag: u64) -> &mut Route {
    routes.entry(tag).or_insert_with(|| {
        let (sender, receiver) = unbounded_channel();
        (sender, Some(receiver))
    })
}

impl Network {
    /// A network over a transport: `sinks[j]` carries frames to operator `j`, none at `j = id`. The transport feeds
    /// the frames from operator `j` into `inboxes[j]`.
    pub fn new(id: usize, sinks: Vec<Option<Arc<dyn FrameSink>>>) -> (Arc<Network>, Vec<Option<Inbox>>) {
        let routes: Vec<Routes> = (0..sinks.len())
            .map(|_| Arc::new(Mutex::new(Some(HashMap::new()))))
            .collect();
        let inboxes = (0..sinks.len())
            .map(|j| {
                (j != id).then(|| Inbox {
                    routes: routes[j].clone(),
                })
            })
            .collect();
        (Network::with_routes(id, sinks, routes), inboxes)
    }

    fn with_routes(id: usize, writers: Vec<Option<Arc<dyn FrameSink>>>, routes: Vec<Routes>) -> Arc<Network> {
        Arc::new(Network {
            id,
            n: writers.len(),
            session: 0,
            // Tag 0 carries the session announcements, so the channels of session 0 start at 1.
            next: AtomicU64::new(1),
            writers,
            routes,
            sent: Arc::default(),
            progress: Arc::default(),
        })
    }

    pub fn channel(self: &Arc<Self>) -> Channel {
        self.channel_among(&(0..self.n).collect::<Vec<_>>())
    }

    pub fn channel_among(self: &Arc<Self>, members: &[usize]) -> Channel {
        let tag = self.session << 32 | self.next.fetch_add(1, Ordering::Relaxed);
        Channel::new(self, tag, members)
    }

    pub fn session(&self, session: u32) -> Arc<Network> {
        Arc::new(Network {
            id: self.id,
            n: self.n,
            session: session as u64,
            next: AtomicU64::new(0),
            writers: self.writers.clone(),
            routes: self.routes.clone(),
            sent: self.sent.clone(),
            progress: self.progress.clone(),
        })
    }

    /// The frames of `tag` from `peer`. A tag has one receiver at a time: once its last receiver is gone, as for the
    /// announcements of a signer that a client drops and builds again, the tag gets a new queue.
    ///
    /// The receiver of a disconnected peer is closed at once, so a channel counts the peer as aborted.
    pub fn receiver(&self, peer: usize, tag: u64) -> UnboundedReceiver<Vec<u64>> {
        let mut routes = self.routes[peer].lock().unwrap();
        let Some(routes) = routes.as_mut() else {
            return unbounded_channel().1;
        };
        let route = route(routes, tag);
        if route.1.is_none() && route.0.is_closed() {
            let (sender, receiver) = unbounded_channel();
            *route = (sender, Some(receiver));
        }
        route.1.take().unwrap()
    }

    pub fn send(&self, peer: usize, tag: u64, words: Vec<u64>) {
        assert!(self.try_send(peer, tag, words), "operator {peer} disconnected");
    }

    /// Sends a frame to `peer`, and returns false if the peer is gone. A channel and the announcements use it, so a
    /// peer that crashed counts as silent, and its absence shows on the receive.
    pub fn try_send(&self, peer: usize, tag: u64, words: Vec<u64>) -> bool {
        self.sent.fetch_add(8 * words.len() as u64, Ordering::Relaxed);
        self.writers[peer].as_ref().unwrap().send(tag, words)
    }
}

pub struct Channel {
    network: Arc<Network>,
    receivers: Vec<Option<UnboundedReceiver<Vec<u64>>>>,
    pub tag: u64,
    pub rounds: u64,
}

impl Channel {
    fn new(network: &Arc<Network>, tag: u64, members: &[usize]) -> Channel {
        Channel {
            network: network.clone(),
            receivers: (0..network.n)
                .map(|j| (j != network.id && members.contains(&j)).then(|| network.receiver(j, tag)))
                .collect(),
            tag,
            rounds: 0,
        }
    }

    /// Sends one message to each member.
    pub fn send(&self, outgoing: Vec<Vec<u64>>) {
        for (j, words) in outgoing.into_iter().enumerate() {
            if self.receivers[j].is_some() {
                self.network.try_send(j, self.tag, words);
            }
        }
    }

    /// The next ready message of a member `j` with `waiting[j]`. A member that aborts gives no message.
    pub async fn receive(&mut self, waiting: &[bool]) -> (usize, Option<Vec<u64>>) {
        let receivers = self.receivers.iter_mut().enumerate();
        let receives = receivers
            .filter_map(|(j, receiver)| Some((j, receiver.as_mut()?)))
            .filter(|&(j, _)| waiting[j])
            .map(|(j, receiver)| Box::pin(async move { (j, receiver.recv().await) }));
        select_all(receives).await.0
    }

    /// One round, which sends one message to each member and receives one message from each member.
    pub async fn exchange(&mut self, outgoing: Vec<Vec<u64>>) -> Result<Vec<Vec<u64>>, String> {
        self.send(outgoing);
        let receives = self.receivers.iter_mut().enumerate().map(|(j, receiver)| async move {
            match receiver {
                Some(receiver) => receiver.recv().await.ok_or_else(|| format!("operator {j} aborts")),
                None => Ok(vec![]),
            }
        });
        let received = try_join_all(receives).await?;
        self.rounds += 1;
        Ok(received)
    }

    pub async fn exchange_bytes(&mut self, outgoing: Vec<Vec<u8>>) -> Result<Vec<Vec<u8>>, String> {
        let outgoing = outgoing.iter().map(|bytes| pack(bytes)).collect();
        let received = self.exchange(outgoing).await?;
        Ok(received.iter().map(|words| unpack(words)).collect())
    }
}

impl Channel {
    /// Sends one message to each member, then takes the first message of each member until `enough` holds for the
    /// messages so far, in the order they arrive. It gives the messages, none for a member that aborts or has not
    /// sent yet, whether `enough` held (false once every member has sent or aborted without it), and the members it
    /// still waits for.
    pub async fn gather_bytes(
        &mut self,
        outgoing: Vec<Vec<u8>>,
        mut enough: impl FnMut(&[Option<Vec<u8>>]) -> bool,
    ) -> (Vec<Option<Vec<u8>>>, bool, Vec<bool>) {
        self.send(outgoing.iter().map(|bytes| pack(bytes)).collect());
        let mut waiting: Vec<bool> = self.receivers.iter().map(Option::is_some).collect();
        let mut received = vec![None; self.network.n];
        while !enough(&received) {
            if !waiting.contains(&true) {
                return (received, false, waiting);
            }
            let (j, words) = self.receive(&waiting).await;
            waiting[j] = false;
            received[j] = words.map(|words| unpack(&words));
        }
        self.rounds += 1;
        (received, true, waiting)
    }

    /// Takes the first message of each member still `waiting`, for at most `linger`, and then drops the channel. A
    /// round that ends before all members sent moves its channel here, so the late messages land in its queues rather
    /// than in new routes that nothing removes.
    pub async fn drain(mut self, mut waiting: Vec<bool>, linger: Duration) {
        let _ = tokio::time::timeout(linger, async {
            while waiting.contains(&true) {
                let (j, _) = self.receive(&waiting).await;
                waiting[j] = false;
            }
        })
        .await;
    }
}

impl Drop for Channel {
    fn drop(&mut self) {
        for (j, receiver) in self.receivers.iter().enumerate() {
            if let (Some(_), Some(writer)) = (receiver, &self.network.writers[j]) {
                writer.send(self.tag | ABORT, vec![]);
            }
        }
        for routes in &self.network.routes {
            if let Some(routes) = routes.lock().unwrap().as_mut() {
                routes.remove(&self.tag);
            }
        }
    }
}

pub fn pack(bytes: &[u8]) -> Vec<u64> {
    let mut words = vec![0; 1 + bytes.len().div_ceil(8)];
    words[0] = bytes.len() as u64;
    cast_slice_mut(&mut words[1..])[..bytes.len()].copy_from_slice(bytes);
    words
}

pub fn unpack(words: &[u64]) -> Vec<u8> {
    words
        .first()
        .map_or(vec![], |&length| cast_slice(&words[1..])[..length as usize].to_vec())
}

pub async fn write_frame(stream: &mut (impl AsyncWrite + Unpin), bytes: &[u8]) {
    stream.write_u64_le(bytes.len() as u64).await.unwrap();
    stream.write_all(bytes).await.unwrap();
}

pub async fn read_frame(stream: &mut (impl AsyncRead + Unpin)) -> Vec<u8> {
    let mut bytes = vec![0; stream.read_u64_le().await.unwrap() as usize];
    stream.read_exact(&mut bytes).await.unwrap();
    bytes
}

#[cfg(test)]
mod tests {
    use tokio::runtime::Runtime;

    use crate::node::net::*;

    /// A transport whose peer is gone: it takes no frame.
    struct Gone;

    impl FrameSink for Gone {
        fn send(&self, _: u64, _: Vec<u64>) -> bool {
            false
        }
    }

    #[test]
    fn a_disconnected_peer_counts_as_aborted_and_sending_to_it_does_not_panic() {
        let (network, inboxes) = Network::new(0, vec![None, Some(Arc::new(Gone))]);
        inboxes[1].as_ref().unwrap().disconnect();
        assert!(!network.try_send(1, 0, vec![1]));
        let (received, enough, waiting) = Runtime::new().unwrap().block_on(async {
            let mut channel = network.channel();
            channel
                .gather_bytes(vec![vec![1]; 2], |received| received[1].is_some())
                .await
        });
        assert_eq!(
            (received, enough, waiting),
            (vec![None, None], false, vec![false, false])
        );
    }
}
