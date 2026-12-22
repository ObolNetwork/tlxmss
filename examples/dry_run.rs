//! Prints the leaves per second of one operator of `n` against an echo: `dry_run <n> [seconds] [threads]`.

use std::time::Duration;

fn main() {
    let mut args = std::env::args()
        .skip(1)
        .map(|arg| arg.parse::<u64>().expect("a number"));
    let n = args.next().expect("the number of operators") as usize;
    let seconds = args.next().unwrap_or(30);
    let threads = args.next().map_or_else(
        || std::thread::available_parallelism().map_or(1, |n| n.get()),
        |t| t as usize,
    );
    let run = tlxmss::dkg::dry_run::operator(n, threads, Duration::from_secs(seconds)).expect("a dry run");
    println!(
        "{n} operators, {threads} threads: {:.1} leaves/s, {:.0} bytes sent per leaf, {} rounds for a batch of {:.2} leaves",
        run.leaves_per_second, run.bytes_per_leaf, run.rounds_per_batch, run.leaves_per_batch
    );
}
