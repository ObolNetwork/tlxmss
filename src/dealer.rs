//! This module is the trusted dealer, the reference of the DKG. `keygen` is `KeyGen` of PRAWNS for a leanXMSS key. It
//! computes in the clear the values that the ceremonies open in MPC, and it writes the same signing setup to disk. So
//! the tests compare the DKG with it.

use std::array::from_fn;
use std::path::Path;

use rand::{CryptoRng, Rng};

use crate::dkg::mpc::MpcGroup;
use crate::node::store::{self, Tree};
use crate::prawns::{ChainRow, Group, Key, Operator, prf};
use crate::ranges::Ranges;
use crate::wots::{self, Digest, MAX_KEYS, PrfInput, V, prf_address, randomizer_address, xor};

/// The WOTS key generation for the one-time keys `keys`, in the clear from the seeds of all terms. It gives the
/// leaves, the rows of `cpk` and the commitments that a ceremony opens.
pub fn keygen_wots(
    all_seeds: &[Key],
    public_parameter: Digest,
    keys: &[u32],
) -> (Vec<Digest>, Vec<ChainRow>, Vec<Digest>) {
    let f = |x: PrfInput| prf(all_seeds, x);
    let cpk: Vec<ChainRow> = keys
        .iter()
        .flat_map(|&e| (0..V).map(move |chain| (e, chain)))
        .map(|(e, chain)| {
            let [start, mask_1, mask_2] = from_fn(|position| f(prf_address(e, chain, position)));
            let step = |from, value| wots::chain(&public_parameter, e, chain, from, 1, value);
            let value_1 = step(0, start);
            let value_2 = step(1, value_1);
            [xor(value_1, mask_1), xor(value_2, mask_2), step(2, value_2)]
        })
        .collect();
    let leaves = cpk
        .chunks(V)
        .zip(keys)
        .map(|(cpk, &e)| wots::wots_pk(&public_parameter, e, &from_fn(|chain| cpk[chain][2])))
        .collect();
    let commitments = keys
        .iter()
        .map(|&e| wots::commitment(&public_parameter, e, f(randomizer_address(e))))
        .collect();
    (leaves, cpk, commitments)
}

/// Writes the signing setup of operator `i` to `dirs[i]`, for the leaves `ranges` of the key with these secrets.
pub fn deal(
    dirs: &[impl AsRef<Path>],
    group: &Group,
    public_parameter: Digest,
    all_seeds: &[Key],
    k_ij: &[Vec<Key>],
    ranges: &Ranges,
) {
    assert!(dirs.len() == group.n);
    let keys: Vec<u32> = ranges.leaves().collect();
    let (leaves, cpk, commitments) = keygen_wots(all_seeds, public_parameter, &keys);
    let levels = wots::Levels::new(&public_parameter, ranges, leaves);
    let pk = wots::public_key(&levels.root(), &public_parameter);
    let tree = Tree::bytes(&levels.nodes, &cpk, &commitments);
    for (id, dir) in dirs.iter().enumerate() {
        operator(group, id, public_parameter, all_seeds, k_ij).write(dir.as_ref(), group);
        store::write_tree(dir.as_ref(), ranges, &tree);
        store::write_pk(dir.as_ref(), &pk);
    }
}

/// `KeyGen` of PRAWNS for a leanXMSS key of `n = dirs.len()` operators with the first `leaves` keys. The threshold is
/// `t = (n + 1) / 2`, as in the DKG. It samples the secrets, writes the signing setup of each operator with `deal`, and
/// drops the secrets.
/// The tree has the next power of two of `leaves` keys.
pub fn keygen(dirs: &[impl AsRef<Path>], leaves: u32, rng: &mut impl CryptoRng) {
    assert!((1..=MAX_KEYS).contains(&leaves));
    keygen_ranges(dirs, &Ranges::prefix(leaves.next_power_of_two()).unwrap(), rng)
}

/// As [`keygen`], for the leaves `ranges`.
pub fn keygen_ranges(dirs: &[impl AsRef<Path>], ranges: &Ranges, rng: &mut impl CryptoRng) {
    let group = Group::new(dirs.len().div_ceil(2));
    let (all_seeds, k_ij) = secrets(&group, rng);
    deal(dirs, &group, rng.random(), &all_seeds, &k_ij, ranges)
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

/// The PRSS keys of all MPC terms of `group`. At `n = 2t - 1` they are the seeds `all_seeds` of the signing terms, as
/// the DKG has them, and else fresh keys.
pub fn mpc_keys(group: &MpcGroup, all_seeds: &[Key], rng: &mut impl CryptoRng) -> Vec<Key> {
    match group.coincides() {
        true => all_seeds.to_vec(),
        false => (0..group.terms.len()).map(|_| rng.random()).collect(),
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
    use rand::SeedableRng;
    use rand::rngs::StdRng;

    use crate::dealer::*;
    use crate::node::serve;
    use crate::node::store::tests::temp_dirs;
    use crate::prawns::tests::local_networks;

    /// `keygen` deals the first `leaves` keys to 3 operators. The quorum of operators 1 and 2 signs at `leaf` from the
    /// files, in two requests that give one signature. It returns the count of the keys of the tree.
    fn a_quorum_signs(leaves: u32, leaf: u32) -> usize {
        let (dirs, message, quorum) = (temp_dirs(3), [3; wots::MESSAGE_LEN], [1, 2]);
        keygen(&dirs, leaves, &mut StdRng::from_os_rng());
        let verifies = local_networks(2, async |network, _| {
            let dir = &dirs[network.id];
            let key = crate::signer::KeyShare::from_prawns(dir).unwrap();
            // Each request runs its two sessions on their own networks, as an operator does.
            let request = async |session: u32| {
                serve::acknowledge(dir, &network.session(session), leaf, &message, 3)
                    .await
                    .unwrap();
                match quorum.contains(&network.id) {
                    true => Some(
                        serve::sign(&key, dir, &network.session(session + 1), leaf, &quorum, &message)
                            .await
                            .unwrap(),
                    ),
                    false => None,
                }
            };
            let (first, second) = (request(1).await, request(3).await);
            assert_eq!(first, second);
            first.is_none_or(|signature| {
                wots::signature_leaf(&signature) == Some(leaf)
                    && wots::verify(&store::read_pk(dir), &message, &signature)
            })
        });
        assert_eq!(verifies, [true; 3]);
        Tree::open(&dirs[0]).keys()
    }

    #[test]
    fn a_quorum_signs_at_the_last_key_of_a_tree_of_the_first_keys_with_the_setup_of_the_dealer() {
        assert_eq!(a_quorum_signs(3, 3), 4);
    }
}
