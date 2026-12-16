use std::num::NonZeroUsize;
use std::path::{Path, PathBuf};
use std::process::exit;
use std::str::FromStr;
use std::time::Duration;
use std::{env, fs, io, thread};

use clap::{Parser, ValueEnum};
use tikv_jemallocator::Jemalloc;
use tlxmss::dkg::mpc::LANES;
use tlxmss::dkg::mpc::reshare::Reshare;
use tlxmss::dkg::{BATCH_SIZE, Settings};
use tlxmss::keystore::{Kdf, Keystore};
use tlxmss::node::serve::{KeySource, Session};
use tlxmss::node::{net, serve};
use tlxmss::ranges::Ranges;
use tlxmss::signer::{self, KeyShare};
use tlxmss::steps::{Mode, Signer};
use tlxmss::wots;
use tokio::net::TcpStream;
use tracing_forest::ForestLayer;
use tracing_forest::printer::{MakeStderr, PrettyPrinter};
use tracing_forest::tag::NoTag;
use tracing_subscriber::filter::filter_fn;
use tracing_subscriber::fmt::format::FmtSpan;
use tracing_subscriber::layer::SubscriberExt;
use tracing_subscriber::util::SubscriberInitExt;
use tracing_subscriber::{EnvFilter, Layer, Registry, fmt};
use zeroize::Zeroizing;

#[global_allocator]
static GLOBAL: Jemalloc = Jemalloc;

#[derive(Parser)]
#[command(about = "A t-of-n threshold leanXMSS key (EIP-8450)")]
enum Command {
    #[command(about = "Runs one operator, which connects to all others and then accepts commands")]
    Serve {
        #[arg(long, help = "The host:port of this operator for the other operators")]
        addr: String,
        #[arg(long, help = "The host:port of this operator for admin commands, none if not given")]
        admin: Option<String>,
        #[arg(
            long,
            required = true,
            help = "The party host:port of another operator, once for each other operator"
        )]
        peers: Vec<String>,
        #[arg(
            long,
            required_unless_present = "keystore",
            conflicts_with = "keystore",
            help = "The directory of the key share of this operator, where the DKG writes it"
        )]
        sk: Option<PathBuf>,
        #[arg(
            long,
            requires_all = ["cache", "data_dir"],
            help = "A keystore of `export` in place of --sk, with its password in TLXMSS_PASSWORD or --password-file"
        )]
        keystore: Option<PathBuf>,
        #[arg(long, help = "The public cache of the keystore")]
        cache: Option<PathBuf>,
        #[arg(long, help = "The directory of the leaf records of a keystore")]
        data_dir: Option<PathBuf>,
        #[arg(long, help = "A file that holds the password of the keystore")]
        password_file: Option<PathBuf>,
        #[arg(
            long,
            help = "The threshold t of a new key: (n + 1) / 2 if not given for an odd count n of operators, required for an even n"
        )]
        threshold: Option<usize>,
        #[arg(
            long,
            value_enum,
            default_value_t = Reshare::Collector,
            help = "Peer mode for 1 round per AND layer"
        )]
        reshare: Reshare,
        #[arg(
            long,
            default_value_t = BATCH_SIZE,
            value_parser = parse_batch_size,
            help = "The chains of a chain batch and the keys of a commitment batch, a multiple of 4 that all operators share"
        )]
        batch_size: usize,
        #[arg(
            long,
            default_value_t = NonZeroUsize::new(2 * thread::available_parallelism().unwrap().get()).unwrap(),
            help = "The batches that this operator runs at the same time"
        )]
        concurrency: NonZeroUsize,
        #[arg(
            long,
            default_value_t = 86_400,
            help = "The seconds that a key ceremony can take before this operator votes for its abort"
        )]
        time_limit: u64,
        #[arg(
            long,
            default_value_t = 60,
            help = "The seconds that a signing, with its acknowledgements, can take before it fails"
        )]
        sign_timeout: u64,
        #[arg(
            long,
            help = "The acknowledgements of one message that a signing needs, Q: floor((n + t - 1) / 2) + 1 if not given. It must satisfy t <= Q <= n and 2Q - n - 1 >= 1"
        )]
        ack_quorum: Option<usize>,
    },
    #[command(about = "Writes the key share of a DKG directory to a keystore and its public cache")]
    Export {
        #[arg(long, help = "The directory of the key share, as for serve --sk")]
        sk: PathBuf,
        #[arg(long, help = "The new keystore file")]
        out: PathBuf,
        #[arg(long, help = "The new public cache file")]
        cache: PathBuf,
        #[arg(long, help = "A file that holds the password, else TLXMSS_PASSWORD")]
        password_file: Option<PathBuf>,
        #[arg(long, value_enum, default_value_t = KdfName::Scrypt, help = "The key derivation of the keystore")]
        kdf: KdfName,
        #[arg(
            long,
            help = "The name and version of the leaf layout the key was made for, as the keystore's layout (e.g. gasper-v0)"
        )]
        layout: Option<String>,
    },
    #[command(about = "Generates the key and its tree of the given leaves, and prints the public key")]
    Dkg {
        #[arg(long, help = "The admin host:port of an operator")]
        admin: String,
        #[arg(
            long,
            required_unless_present = "range",
            conflicts_with = "range",
            help = "The count of the first keys of the tree of height 32 that the ceremony generates, a power of two up to 2^31"
        )]
        leaves: Option<u32>,
        #[arg(
            long,
            value_parser = parse_range,
            help = "A range FIRST-LAST of leaves of the key, inclusive; repeat for several ranges (at most 16, 2^31 leaves in all)"
        )]
        range: Vec<(u32, u32)>,
        #[arg(
            long,
            default_value_t = 0,
            help = "Also make the validator's VRF tree over slots 0..N, from a seed all operators know; prints its root to stderr"
        )]
        vrf_slots: u32,
        #[arg(
            long,
            help = "The threshold t of the key, else the --threshold of each operator's serve"
        )]
        threshold: Option<usize>,
    },
    #[command(about = "Signs a 40-byte message at a leaf and prints the signature")]
    Sign {
        #[arg(long, help = "The admin host:port of an operator")]
        admin: String,
        #[arg(long, help = "The leaf index, below the count of the keys of the ceremony")]
        leaf: u32,
        #[arg(
            long,
            help = "An operator of the quorum, once for each of the t operators, the first t operators if not given"
        )]
        quorum: Vec<usize>,
        #[arg(
            long,
            help = "The 40-byte message in hex (an Ethereum signing root is 32 bytes and 8 zero bytes)"
        )]
        msg: Hex,
    },
    #[command(
        subcommand,
        about = "Moves the leaf records of a keystore in and out as EIP-8559 signing protection files"
    )]
    SigningProtection(SigningProtection),
    #[command(about = "Verifies a signature with the unmodified leanXMSS verifier of leanVM")]
    Verify {
        #[arg(long, help = "The public key in hex")]
        pk: Hex,
        #[arg(long, help = "The message in hex")]
        msg: Hex,
        #[arg(long, help = "The signature in hex")]
        sig: Hex,
    },
}

/// The key share and the records that an EIP-8559 export or import reads.
#[derive(clap::Args)]
struct RecordsArgs {
    #[arg(
        long,
        help = "The keystore of the key share, with its password in TLXMSS_PASSWORD or --password-file"
    )]
    keystore: PathBuf,
    #[arg(long, help = "The public cache of the keystore")]
    cache: PathBuf,
    #[arg(
        long,
        help = "The directory of the leaf records of the signer, the `records` of tlxmss_signer_open"
    )]
    data_dir: PathBuf,
    #[arg(long, help = "A file that holds the password of the keystore")]
    password_file: Option<PathBuf>,
    #[arg(
        long,
        value_parser = parse_root,
        help = "The genesis_validators_root of the chain in hex, 32 bytes: tlxmss knows no chain"
    )]
    genesis_validators_root: [u8; 32],
}

#[derive(clap::Subcommand)]
enum SigningProtection {
    #[command(
        about = "Writes the used leaves of every partition of the records as an EIP-8559 file; run it only while no signer runs"
    )]
    Export {
        #[command(flatten)]
        records: RecordsArgs,
        #[arg(
            long,
            help = "The new EIP-8559 file, written with mode 0600; standard output if not given"
        )]
        out: Option<PathBuf>,
    },
    #[command(
        about = "Imports an EIP-8559 file into the records as a union, leaving every partition at recovery level 1 (pending its fence); run it only while no signer runs"
    )]
    Import {
        #[command(flatten)]
        records: RecordsArgs,
        #[arg(long, help = "The EIP-8559 file")]
        file: PathBuf,
    },
}

async fn request(address: &str, request: Session) -> Vec<u8> {
    let mut stream = TcpStream::connect(address).await.unwrap();
    net::write_frame(&mut stream, &request.bytes()).await;
    let reply = net::read_frame(&mut stream).await;
    if reply[0] != 0 {
        eprintln!("{}", String::from_utf8_lossy(&reply[1..]));
        exit(1);
    }
    reply[1..].to_vec()
}

#[tokio::main]
async fn main() {
    Registry::default()
        .with(
            EnvFilter::builder()
                .with_default_directive(tracing::Level::INFO.into())
                .from_env_lossy(),
        )
        .with(ForestLayer::new(PrettyPrinter::new().writer(MakeStderr), NoTag))
        // The forest printer gives a span only the time in which it runs. This layer prints the
        // busy time and the idle time of each span when it closes, and their sum is the elapsed
        // time.
        .with(
            fmt::layer()
                .with_span_events(FmtSpan::CLOSE)
                .with_writer(io::stderr)
                .with_filter(filter_fn(|metadata| metadata.is_span())),
        )
        .init();
    match Command::parse() {
        Command::Serve {
            addr,
            admin,
            peers,
            sk,
            keystore,
            cache,
            data_dir,
            password_file,
            threshold,
            reshare,
            batch_size,
            concurrency,
            time_limit,
            sign_timeout,
            ack_quorum,
        } => {
            parallel::init();
            let settings = Settings {
                threshold,
                reshare,
                batch_size,
                concurrency: concurrency.get(),
                time_limit: Duration::from_secs(time_limit),
            };
            let source = match (sk, keystore, cache, data_dir) {
                (Some(sk), ..) => KeySource::Dir(sk),
                (None, Some(keystore), Some(cache), Some(records)) => {
                    let password = password(password_file.as_deref());
                    let keystore = Keystore::read(&keystore).unwrap_or_else(fail);
                    let key = KeyShare::from_keystore(&keystore, &password, &cache).unwrap_or_else(fail);
                    KeySource::Keystore {
                        key: Box::new(key),
                        records,
                    }
                }
                _ => unreachable!("clap requires --sk or --keystore, --cache and --data-dir"),
            };
            serve::serve(
                &addr,
                admin.as_deref(),
                peers,
                source,
                settings,
                Duration::from_secs(sign_timeout),
                ack_quorum,
            )
            .await
        }
        Command::Export {
            sk,
            out,
            cache,
            password_file,
            kdf,
            layout,
        } => {
            let password = password(password_file.as_deref());
            let kdf = match kdf {
                KdfName::Scrypt => Kdf::default(),
                KdfName::Pbkdf2 => Kdf::Pbkdf2 { c: 262_144 },
            };
            let keystore =
                signer::export_layout(&sk, &password, kdf, layout.as_deref(), &out, &cache).unwrap_or_else(fail);
            eprintln!(
                "cache.sha256 {} cache.size {}",
                keystore.cache.sha256, keystore.cache.size
            );
            println!("{}", keystore.pubkey);
        }
        Command::Dkg {
            admin,
            leaves,
            range,
            vrf_slots,
            threshold,
        } => {
            let ranges = match leaves {
                Some(leaves) if !leaves.is_power_of_two() => Err(format!("the leaves {leaves} are not a power of two")),
                Some(leaves) => Ranges::prefix(leaves),
                None => Ranges::new(range),
            };
            let session = Session::Keygen {
                ranges: ranges.unwrap_or_else(fail),
                vrf_slots,
                threshold,
            };
            let reply = request(&admin, session).await;
            if reply.len() == tlxmss::wots::PUB_KEY_SIZE + lean_vrf::VRF_VALUE_LEN {
                eprintln!("vrf_root {}", hex::encode(&reply[tlxmss::wots::PUB_KEY_SIZE..]));
            }
            println!("{}", hex::encode(&reply[..tlxmss::wots::PUB_KEY_SIZE]))
        }
        Command::Sign {
            admin,
            leaf,
            quorum,
            msg,
        } => {
            println!(
                "{}",
                hex::encode(
                    request(
                        &admin,
                        Session::Sign {
                            leaf,
                            quorum,
                            message: msg.0,
                        }
                    )
                    .await
                )
            )
        }
        Command::SigningProtection(SigningProtection::Export { records, out }) => {
            let signer = open_records(&records, Mode::Resume);
            for (first, last) in signer.guard().partitions() {
                if signer.guard().state(first).is_ok_and(|region| region.pending()) {
                    eprintln!(
                        "the range [{first}, {last}] awaits its recovery fence, so the file marks it used whole: \
                         export after the fence"
                    );
                }
            }
            let json = signer.export_8559(&records.genesis_validators_root);
            match out {
                Some(out) => write_private(&out, json.as_bytes()).unwrap_or_else(fail),
                None => print!("{json}"),
            }
        }
        Command::SigningProtection(SigningProtection::Import { records, file }) => {
            let json = fs::read_to_string(&file).unwrap_or_else(|error| fail(format!("{}: {error}", file.display())));
            // Checked against the keystore's clear key first: a refused file must not leave the records pending.
            let public = Keystore::read(&records.keystore)
                .and_then(|keystore| keystore.public())
                .unwrap_or_else(fail);
            tlxmss::interchange::read(&json, &public.pubkey, &records.genesis_validators_root).unwrap_or_else(fail);
            let signer = open_records(&records, Mode::Recover);
            let imported = signer
                .import_8559(&records.genesis_validators_root, &json)
                .unwrap_or_else(fail);
            for (first, last) in &imported.ranges {
                eprintln!("used {first}-{last}");
            }
            if imported.signed_blocks + imported.signed_attestations > 0 {
                eprintln!(
                    "not imported: {} signed blocks and {} signed attestations; import the file into the validator \
                     client's slashing protection too",
                    imported.signed_blocks, imported.signed_attestations
                );
            }
            eprintln!("every partition awaits its recovery fence (recovery level 1)");
        }
        Command::Verify { pk, msg, sig } => {
            let valid = wots::verify(&pk.0, &msg.0, &sig.0);
            println!("{valid}");
            exit(!valid as i32);
        }
    }
}

#[derive(Clone, ValueEnum)]
enum KdfName {
    Scrypt,
    Pbkdf2,
}

/// The password of a keystore, from the file without a final newline, or else from `TLXMSS_PASSWORD`, zeroed on drop.
fn password(file: Option<&Path>) -> Zeroizing<String> {
    match file {
        Some(file) => {
            let text = Zeroizing::new(
                fs::read_to_string(file).unwrap_or_else(|error| fail(format!("{}: {error}", file.display()))),
            );
            Zeroizing::new(text.strip_suffix('\n').unwrap_or(&text).to_string())
        }
        None => Zeroizing::new(
            env::var("TLXMSS_PASSWORD").unwrap_or_else(|_| fail("give --password-file or TLXMSS_PASSWORD")),
        ),
    }
}

/// The signer of the keystore of `records`, its records opened in `mode`.
fn open_records(records: &RecordsArgs, mode: Mode) -> Signer {
    let password = password(records.password_file.as_deref());
    Signer::open(&records.keystore, &password, &records.cache, &records.data_dir, mode).unwrap_or_else(fail)
}

/// Writes `bytes` to a new file at `path` with mode 0600, through a synced temporary file renamed over it.
fn write_private(path: &Path, bytes: &[u8]) -> Result<(), String> {
    use std::io::Write as _;
    use std::os::unix::fs::OpenOptionsExt as _;
    let at = |error: io::Error| format!("{}: {error}", path.display());
    let mut temporary = path.as_os_str().to_owned();
    temporary.push(".tmp");
    let temporary = PathBuf::from(temporary);
    let mut file = fs::OpenOptions::new()
        .write(true)
        .create_new(true)
        .mode(0o600)
        .open(&temporary)
        .map_err(at)?;
    file.write_all(bytes).and_then(|()| file.sync_all()).map_err(at)?;
    fs::rename(&temporary, path).map_err(at)
}

/// A 32-byte root in hex, with or without `0x`.
fn parse_root(text: &str) -> Result<[u8; 32], String> {
    hex::decode(text.strip_prefix("0x").unwrap_or(text))
        .ok()
        .and_then(|bytes| bytes.try_into().ok())
        .ok_or_else(|| "not 32 bytes in hex".into())
}

fn fail<T>(error: impl std::fmt::Display) -> T {
    eprintln!("{error}");
    exit(1)
}

#[derive(Clone)]
struct Hex(Vec<u8>);

impl FromStr for Hex {
    type Err = hex::FromHexError;

    fn from_str(text: &str) -> Result<Hex, hex::FromHexError> {
        hex::decode(text.strip_prefix("0x").unwrap_or(text)).map(Hex)
    }
}

/// A range `FIRST-LAST` of leaves, inclusive.
fn parse_range(text: &str) -> Result<(u32, u32), String> {
    let (first, last) = text.split_once('-').ok_or("a range is FIRST-LAST")?;
    let number = |text: &str| text.trim().parse::<u32>().map_err(|error| format!("{text}: {error}"));
    Ok((number(first)?, number(last)?))
}

fn parse_batch_size(text: &str) -> Result<usize, String> {
    match text.parse::<usize>() {
        Ok(batch_size) if batch_size > 0 && batch_size.is_multiple_of(LANES) => Ok(batch_size),
        _ => Err(format!("must be a positive multiple of {LANES}")),
    }
}
