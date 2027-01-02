use std::num::NonZeroUsize;
use std::path::{Path, PathBuf};
use std::process::exit;
use std::str::FromStr;
use std::time::Duration;
use std::{env, fs, io, thread};

use clap::{Parser, ValueEnum};
use tlxmss::dkg::mpc::LANES;
use tlxmss::dkg::mpc::reshare::Reshare;
use tlxmss::dkg::{BATCH_SIZE, Settings};
use tlxmss::keystore::{Kdf, Keystore, Origin};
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

#[cfg(feature = "jemalloc")]
#[global_allocator]
static GLOBAL: tikv_jemallocator::Jemalloc = tikv_jemallocator::Jemalloc;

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
            value_enum,
            default_value_t = OriginName::Dkg,
            help = "Who made the key of --keystore: a keystore of another origin is refused (dealer for `tlxmss deal`)"
        )]
        origin: OriginName,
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
        #[arg(long, help = "The chain the key is for, the keystore's chain_id (1 for mainnet)")]
        chain_id: u32,
    },
    #[command(
        about = "Deals a key alone, as a trusted dealer that sees every secret: writes each operator's keystore (origin dealer), cache, provisioned leaf records, one-off round-1 values and manifest"
    )]
    Deal(DealArgs),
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

/// The arguments of `tlxmss deal`. The layout's parameters are those of charon's `alpha pq dkg`.
#[derive(clap::Args)]
struct DealArgs {
    #[arg(long, help = "The threshold t: 2-of-3, 3-of-4, 3-of-5, as the DKG supports")]
    threshold: usize,
    #[arg(long, help = "The count n of operators")]
    operators: usize,
    #[arg(long, value_enum, help = "The leaf layout of the key")]
    layout: LayoutName,
    #[arg(long, help = "The chain the keys are for, the keystores' chain_id (1 for mainnet)")]
    chain_id: u32,
    #[arg(long, value_enum, default_value_t = RoleName::Core, help = "The attesting role at generation, for orbit-v0")]
    role: RoleName,
    #[arg(
        long,
        value_enum,
        default_value_t = ProfileName::Devnet,
        help = "The network sizing of orbit-v0's proposer and preferences classes: mainnet (large networks) or devnet"
    )]
    profile: ProfileName,
    #[arg(long, help = "The anchor epoch of the layout, the network's PQ fork epoch")]
    anchor_epoch: u64,
    #[arg(
        long,
        help = "The first epoch of the key's attestation window, the anchor epoch if not given"
    )]
    start_epoch: Option<u64>,
    #[arg(long, default_value_t = tlxmss::layout::DEVNET_LIFETIME_EPOCHS, help = "The epochs of the attestation window (246544 for about 3 years)")]
    lifetime_epochs: u64,
    #[arg(
        long,
        help = "The leaves of every class of the key, a power of two up to 65536, else the lifetime's default"
    )]
    class_leaves: Option<u32>,
    #[arg(
        long,
        help = "The leaves of the PTC class (orbit-v0: its window), after --class-leaves"
    )]
    ptc_leaves: Option<u32>,
    #[arg(long, default_value_t = 0, help = "The slots of the key's VRF tree, 0 for none")]
    vrf_slots: u32,
    #[arg(long, default_value_t = 0, help = "The first slot of the VRF tree")]
    vrf_first_slot: u32,
    #[arg(
        long = "output-dir",
        required = true,
        help = "The output directory of an operator, new or empty, once for each operator in index order"
    )]
    output_dirs: Vec<PathBuf>,
    #[arg(
        long = "password-file",
        required = true,
        help = "A file that holds the keystore password: once for all operators, or once for each operator"
    )]
    password_files: Vec<PathBuf>,
    #[arg(long, value_enum, default_value_t = KdfName::Scrypt, help = "The key derivation of the keystores")]
    kdf: KdfName,
    #[arg(long, help = "Prints the outcome as JSON on standard output")]
    json: bool,
    #[cfg(feature = "dealer-test-seed")]
    #[arg(long, value_parser = parse_root, help = "TEST ONLY: the 32-byte seed in hex, for deterministic keys")]
    test_seed: Option<[u8; 32]>,
}

#[derive(Clone, Copy, ValueEnum)]
enum LayoutName {
    #[value(name = "gasper-v0")]
    GasperV0,
    #[value(name = "orbit-v0")]
    OrbitV0,
    #[value(name = "orbit-v0-minimal")]
    OrbitV0Minimal,
}

#[derive(Clone, Copy, ValueEnum)]
enum RoleName {
    Core,
    Orbit,
}

#[derive(Clone, Copy, ValueEnum)]
enum ProfileName {
    Mainnet,
    Devnet,
}

#[derive(Clone, Copy, ValueEnum)]
enum OriginName {
    Dkg,
    Dealer,
}

impl OriginName {
    fn origin(self) -> Origin {
        match self {
            OriginName::Dkg => Origin::Ceremony,
            OriginName::Dealer => Origin::Dealer,
        }
    }
}

/// Runs `tlxmss deal`.
fn deal(args: DealArgs) {
    use tlxmss::dealer::{self, DealSpec, LayoutParams};
    use tlxmss::layout::{Layout, RareClass, Role};
    let n = args.operators;
    if args.output_dirs.len() != n {
        fail::<()>(format!("give --output-dir once for each of the {n} operators"));
    }
    let passwords: Vec<Zeroizing<String>> = match args.password_files.len() {
        1 => vec![password(Some(&args.password_files[0])); n],
        count if count == n => args.password_files.iter().map(|file| password(Some(file))).collect(),
        _ => fail(format!(
            "give --password-file once, or once for each of the {n} operators"
        )),
    };
    let start = args.start_epoch.unwrap_or(args.anchor_epoch);
    let (mut layout, role) = match args.layout {
        LayoutName::GasperV0 => (Layout::gasper_v0(args.anchor_epoch, args.lifetime_epochs), None),
        LayoutName::OrbitV0 | LayoutName::OrbitV0Minimal => {
            let (role, name) = match args.role {
                RoleName::Core => (Role::Core, "core"),
                RoleName::Orbit => (Role::Orbit, "orbit"),
            };
            let profile = match args.profile {
                ProfileName::Mainnet => tlxmss::layout::Profile::Mainnet,
                ProfileName::Devnet => tlxmss::layout::Profile::Devnet,
            };
            (
                Layout::orbit_v0_plan(
                    args.anchor_epoch,
                    role,
                    args.lifetime_epochs,
                    profile,
                    matches!(args.layout, LayoutName::OrbitV0),
                ),
                Some(name.to_string()),
            )
        }
    };
    if let Some(leaves) = args.class_leaves {
        let classes: Vec<RareClass> = tlxmss::layout::ALL_CLASSES
            .into_iter()
            .filter(|&class| layout.has_class(class))
            .collect();
        layout = layout.with_classes(leaves, &classes).unwrap_or_else(fail);
    }
    if let Some(leaves) = args.ptc_leaves {
        layout = layout.with_class_leaves(RareClass::Ptc, leaves).unwrap_or_else(fail);
    }
    let ranges = layout.key_ranges(start, args.lifetime_epochs).unwrap_or_else(fail);
    let spec = DealSpec {
        threshold: args.threshold,
        operators: n,
        ranges,
        layout: Some(layout.id().to_string()),
        layout_params: Some(LayoutParams {
            anchor_epoch: args.anchor_epoch,
            role,
            start_epoch: start,
            lifetime_epochs: args.lifetime_epochs,
        }),
        vrf_slots: (args.vrf_slots > 0).then(|| {
            let last = args.vrf_first_slot.checked_add(args.vrf_slots - 1);
            (
                args.vrf_first_slot,
                last.unwrap_or_else(|| fail("the VRF slots pass 2^32")),
            )
        }),
        kdf: match args.kdf {
            KdfName::Scrypt => Kdf::default(),
            KdfName::Pbkdf2 => Kdf::Pbkdf2 { c: 262_144 },
        },
        chain_id: args.chain_id,
    };
    let passwords: Vec<&str> = passwords.iter().map(|password| password.as_str()).collect();
    parallel::init();
    #[cfg(feature = "dealer-test-seed")]
    let dealt = match args.test_seed {
        Some(seed) => dealer::deal_key_seeded(&spec, &args.output_dirs, &passwords, seed),
        None => dealer::deal_key(&spec, &args.output_dirs, &passwords),
    };
    #[cfg(not(feature = "dealer-test-seed"))]
    let dealt = dealer::deal_key(&spec, &args.output_dirs, &passwords);
    let dealt = dealt.unwrap_or_else(fail);
    let vrf = dealt.vrf.map(
        |vrf| serde_json::json!({"root": hex::encode(vrf.root), "slots": {"first": vrf.slots.0, "last": vrf.slots.1}}),
    );
    let outcome = serde_json::json!({
        "origin": Origin::Dealer.name(),
        "deal_id": hex::encode(dealt.deal_id),
        "pubkey": hex::encode(dealt.public_key),
        "threshold": args.threshold,
        "operators": n,
        "layout": layout.id(),
        "leaves": dealt.ranges.leaves().count(),
        "ranges": dealt.ranges.as_slice().iter().map(|&(first, last)| serde_json::json!({"first": first, "last": last})).collect::<Vec<_>>(),
        "vrf": vrf,
        "cache": {
            "sha256": hex::encode(dealt.cache.sha256),
            "size": dealt.cache.size,
            "hash_tree_root": dealt.cache.hash_tree_root.map(hex::encode),
        },
        "one_off_rho_leaves": dealt.one_off_rho.len(),
        "output_dirs": args.output_dirs,
    });
    match args.json {
        true => println!("{}", serde_json::to_string_pretty(&outcome).unwrap()),
        false => {
            eprintln!(
                "dealt a {}-of-{n} key of {} leaves (origin dealer: import it with the expected origin dealer)",
                args.threshold,
                dealt.ranges.leaves().count()
            );
            println!("{}", hex::encode(dealt.public_key));
        }
    }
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
        value_enum,
        default_value_t = OriginName::Dkg,
        help = "Who made the key: a keystore of another origin is refused (dealer for `tlxmss deal`)"
    )]
    origin: OriginName,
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
            origin,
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
                    let key = KeyShare::from_keystore_expecting(&keystore, &password, &cache, origin.origin())
                        .unwrap_or_else(fail);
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
            chain_id,
        } => {
            let password = password(password_file.as_deref());
            let kdf = match kdf {
                KdfName::Scrypt => Kdf::default(),
                KdfName::Pbkdf2 => Kdf::Pbkdf2 { c: 262_144 },
            };
            let keystore = signer::export_layout(&sk, &password, kdf, chain_id, layout.as_deref(), &out, &cache)
                .unwrap_or_else(fail);
            eprintln!(
                "cache.sha256 {} cache.size {}",
                keystore.cache.sha256, keystore.cache.size
            );
            println!("{}", keystore.pubkey);
        }
        Command::Deal(args) => deal(args),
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
    Signer::open_expecting(
        &records.keystore,
        &password,
        &records.cache,
        &records.data_dir,
        records.origin.origin(),
        mode,
    )
    .unwrap_or_else(fail)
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
