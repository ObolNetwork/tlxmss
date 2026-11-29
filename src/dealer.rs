//! This module is the trusted dealer, the reference of the DKG. `keygen` is `KeyGen` of PRAWNS for a leanXMSS key. It
//! computes in the clear the values that the ceremonies open in MPC, and it writes the same signing setup to disk. So
//! the tests compare the DKG with it.

use std::array::from_fn;
use std::path::Path;

use futures::executor::block_on;
use rand::{CryptoRng, Rng};

use crate::node::store::{self, BottomTree};
use crate::prawns::{self, ChainRow, Group, Key, Operator};
use crate::wots::{self, Digest, KEYS, LAYER_HEIGHT, Layer, TWEAK_RANDOMIZER, V, layer_address, prf_address, xor};

/// The threshold PRF `F(x)` from the seeds of all terms.
pub fn prf(all_seeds: &[Key], x: Digest) -> Digest {
    let mut inputs = [&prawns::PRF[..], &[0; 32], &x].concat().repeat(all_seeds.len());
    inputs
        .chunks_mut(80)
        .zip(all_seeds)
        .for_each(|(input, seed)| input[32..64].copy_from_slice(seed));
    let mut digests = vec![0; 32 * all_seeds.len()];
    keccak256::hash_many(&inputs, 80, &mut digests);
    digests
        .chunks(32)
        .map(|digest| digest[..16].try_into().unwrap())
        .fold([0; 16], xor)
}

/// The WOTS key generation for the one-time keys `keys` of a layer, in the clear from the seeds of all terms. It gives
/// the leaves, the rows of `cpk`, the commitments and the randomizer value that a ceremony opens. Only a bottom tree
/// has a randomizer value, the one of its top key.
pub fn keygen_wots(
    all_seeds: &[Key],
    public_parameter: Digest,
    layer: Layer,
    keys: &[u32],
) -> (Vec<Digest>, Vec<ChainRow>, Vec<Digest>, Option<Digest>) {
    let f = |x: Digest| prf(all_seeds, x);
    let cpk: Vec<ChainRow> = keys
        .iter()
        .flat_map(|&e| (0..V).map(move |chain| (e, chain)))
        .map(|(e, chain)| {
            let [start, mask_1, mask_2] = from_fn(|position| f(prf_address(layer, e, chain, position)));
            let step = |from, value| wots::chain(&public_parameter, layer as usize, e, chain, from, 1, value);
            let value_1 = step(0, start);
            let value_2 = step(1, value_1);
            [xor(value_1, mask_1), xor(value_2, mask_2), step(2, value_2)]
        })
        .collect();
    let leaves = cpk
        .chunks(V)
        .zip(keys)
        .map(|(cpk, &e)| {
            let ends = from_fn(|chain| cpk[chain][2]);
            wots::wots_leaf_hash(&public_parameter, layer as usize, e, &ends)
        })
        .collect();
    let commitments = match layer {
        Layer::Top => vec![],
        Layer::Bottom => keys
            .iter()
            .map(|&e| {
                let value = f(layer_address(TWEAK_RANDOMIZER, layer, 0, e, 0));
                wots::commitment(&public_parameter, e, value)
            })
            .collect(),
    };
    let randomizer = (layer == Layer::Bottom).then(|| {
        let top_key = keys[0] >> LAYER_HEIGHT;
        f(layer_address(TWEAK_RANDOMIZER, Layer::Top, 0, top_key, 0))
    });
    (leaves, cpk, commitments, randomizer)
}

/// The signature of the root of bottom tree `bottom` with its top key, from the randomizer value `secret` of the key.
fn top_signature(all_seeds: &[Key], public_parameter: Digest, bottom: u32, root: Digest, secret: Digest) -> Vec<u8> {
    let reveal = async |digits: &[usize; V]| {
        let value = |chain: usize| {
            let start = prf(all_seeds, prf_address(Layer::Top, bottom, chain, 0));
            wots::chain(
                &public_parameter,
                Layer::Top as usize,
                bottom,
                chain,
                0,
                digits[chain],
                start,
            )
        };
        Ok((0..V).map(value).collect())
    };
    block_on(wots::wots_sign(
        &public_parameter,
        &secret,
        Layer::Top,
        bottom,
        &root,
        reveal,
    ))
    .unwrap()
}

/// Writes the signing setup of operator `i` to `dirs[i]`, for the first `leaves` keys of the key with these secrets.
///
/// - The keys fill the bottom trees in order. The last tree has the next power of two of its count of keys.
/// - The top tree has one key for each bottom tree, up to the next power of two.
pub fn deal(
    dirs: &[impl AsRef<Path>],
    group: &Group,
    public_parameter: Digest,
    all_seeds: &[Key],
    k_ij: &[Vec<Key>],
    leaves: u64,
) {
    assert!(dirs.len() == group.n && (1..=(KEYS as u64).pow(2)).contains(&leaves));
    let trees = leaves.div_ceil(KEYS as u64) as u32;
    let top_keys: Vec<u32> = (0..trees.next_power_of_two()).collect();
    let (top_leaves, ..) = keygen_wots(all_seeds, public_parameter, Layer::Top, &top_keys);
    let top = wots::levels(&public_parameter, Layer::Top, 0, top_leaves);
    let pk = [top[LAYER_HEIGHT][0], public_parameter].concat();
    for (id, dir) in dirs.iter().enumerate() {
        operator(group, id, public_parameter, all_seeds, k_ij).write(dir.as_ref(), group.t);
        store::write_pk(dir.as_ref(), &pk);
    }
    for bottom in 0..trees {
        let count = (leaves - bottom as u64 * KEYS as u64)
            .min(KEYS as u64)
            .next_power_of_two() as u32;
        let keys: Vec<u32> = (0..count).map(|k| bottom << LAYER_HEIGHT | k).collect();
        let (leaves, cpk, commitments, randomizer) = keygen_wots(all_seeds, public_parameter, Layer::Bottom, &keys);
        let levels = wots::levels(&public_parameter, Layer::Bottom, bottom, leaves);
        let root = levels[LAYER_HEIGHT][0];
        let signature = top_signature(all_seeds, public_parameter, bottom, root, randomizer.unwrap());
        let top_signature = [signature, wots::path(&top, bottom as usize)].concat();
        let tree = BottomTree::bytes(&levels, &cpk, &top_signature, &commitments);
        dirs.iter()
            .for_each(|dir| store::write_tree(dir.as_ref(), bottom, &tree));
    }
}

/// `KeyGen` of PRAWNS for a leanXMSS key of `n = dirs.len()` operators with the first `leaves` keys. The threshold is
/// `t = (n + 1) / 2`, as in the DKG. It samples the secrets, writes the signing setup of each operator with `deal`, and
/// drops the secrets.
pub fn keygen(dirs: &[impl AsRef<Path>], leaves: u64, rng: &mut impl CryptoRng) {
    let group = Group::new(dirs.len().div_ceil(2));
    let (all_seeds, k_ij) = secrets(&group, rng);
    deal(dirs, &group, rng.random(), &all_seeds, &k_ij, leaves)
}

/// The key share of operator `id` from the seeds of all terms and the pair keys of each operator.
pub fn operator(group: &Group, id: usize, public_parameter: Digest, all_seeds: &[Key], k_ij: &[Vec<Key>]) -> Operator {
    Operator {
        id,
        public_parameter,
        sk: group.held(id).iter().map(|&k| all_seeds[k]).collect(),
        k_ij: k_ij[id].clone(),
    }
}

/// Random seeds of all terms and the pair keys of each operator, with `k_ij[i][j] = k_ij[j][i]` and a zero key at `i =
/// j` as `dkg::seed_gen` gives.
pub fn secrets(group: &Group, rng: &mut impl CryptoRng) -> (Vec<Key>, Vec<Vec<Key>>) {
    let all_seeds = (0..group.terms.len()).map(|_| rng.random()).collect();
    let upper: Vec<Vec<Key>> = (0..group.n)
        .map(|_| (0..group.n).map(|_| rng.random()).collect())
        .collect();
    let k_ij = (0..group.n)
        .map(|i| {
            (0..group.n)
                .map(|j| match i == j {
                    true => [0; 32],
                    false => upper[i.min(j)][i.max(j)],
                })
                .collect()
        })
        .collect();
    (all_seeds, k_ij)
}

#[cfg(test)]
mod tests {
    use std::sync::Mutex;
    use std::time::Instant;
    use std::{iter, thread};

    use rand::SeedableRng;
    use rand::rngs::StdRng;

    use crate::dealer::*;
    use crate::node::serve;
    use crate::node::store::tests::temp_dirs;
    use crate::prawns::tests::local_networks;

    /// `keygen` deals the first `leaves` keys to 3 operators. The quorum of operators 1 and 2 signs at `leaf` from the
    /// files, in two requests that give one signature. It returns the count of the keys of the tree of `leaf`.
    fn a_quorum_signs(leaves: u64, leaf: u32) -> usize {
        let (dirs, message, quorum) = (temp_dirs(3), [3; 32], [1, 2]);
        keygen(&dirs, leaves, &mut StdRng::from_os_rng());
        let verifies = local_networks(2, async |network, _| {
            let dir = &dirs[network.id];
            // Each request runs its two sessions on their own networks, as an operator does.
            let request = async |session: u32| {
                serve::acknowledge(dir, &network.session(session), leaf, &message)
                    .await
                    .unwrap();
                match quorum.contains(&network.id) {
                    true => Some(
                        serve::sign(dir, &network.session(session + 1), leaf, &quorum, &message)
                            .await
                            .unwrap(),
                    ),
                    false => None,
                }
            };
            let (first, second) = (request(1).await, request(3).await);
            assert_eq!(first, second);
            first.is_none_or(|signature| {
                signature[..4] == leaf.to_le_bytes() && wots::verify(&store::read_pk(dir), &message, &signature)
            })
        });
        assert_eq!(verifies, [true; 3]);
        BottomTree::open(&dirs[0], leaf >> LAYER_HEIGHT).keys
    }

    #[test]
    fn a_quorum_signs_at_the_last_key_of_a_partial_tree_with_the_setup_of_the_dealer() {
        assert_eq!(a_quorum_signs(3, 3), 4);
    }

    #[test]
    #[ignore]
    fn a_quorum_signs_in_the_partial_second_tree_with_the_setup_of_the_dealer() {
        assert_eq!(a_quorum_signs(KEYS as u64 + 3, KEYS as u32 + 2), 4);
    }

    /// Times the trusted dealer of the bottom trees for one year of 384 s epochs. A t-of-n group has one seed for each
    /// set of `t - 1` operators.
    #[test]
    #[ignore]
    fn the_trusted_dealer_deals_one_year_of_bottom_trees_at_3_of_4_and_5_of_7() {
        let rng = &mut StdRng::from_os_rng();
        let trees = (365 * 86_400_u32).div_ceil(384 * KEYS as u32);
        let keys: Vec<u32> = (0..trees << LAYER_HEIGHT).collect();
        for (t, n) in [(3, 4), (5, 7)] {
            let terms = (0..1u32 << n).filter(|set| set.count_ones() + 1 == t).count();
            let all_seeds: Vec<Key> = (0..terms).map(|_| rng.random()).collect();
            let (chunks, start) = (Mutex::new(keys.chunks(1024)), Instant::now());
            let deal = |chunk| keygen_wots(&all_seeds, [9; 16], Layer::Bottom, chunk).1.len();
            let rows: usize = thread::scope(|s| {
                let workers: Vec<_> = (0..thread::available_parallelism().unwrap().get())
                    .map(|_| s.spawn(|| iter::from_fn(|| chunks.lock().unwrap().next()).map(deal).sum::<usize>()))
                    .collect();
                workers.into_iter().map(|worker| worker.join().unwrap()).sum()
            });
            assert_eq!(rows, keys.len() * V);
            println!("{t}-of-{n}, {terms} seeds, {trees} trees: {:.1?}", start.elapsed());
        }
    }
}
