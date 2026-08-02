//! LST stake-pool voting scenario tests.
//!
//! Models an LST whose stake is spread across 100 validators (10% of cluster
//! stake) and verifies that the pool manager can prove and vote that entire
//! weight without double-counting against validators' remaining stake.

use crate::{merkle_helper::verify_helper, MetaMerkleLeaf, StakeMerkleLeaf};
use anchor_lang::solana_program::hash::{hashv, Hash};
use anchor_lang::prelude::Pubkey;

const LEAF_PREFIX: &[u8] = &[0];
const INTERMEDIATE_PREFIX: &[u8] = &[1];

/// Sorted merkle tree matching on-chain `verify_helper` / tip-distribution hashing.
struct SortedMerkleTree {
    leaf_count: usize,
    nodes: Vec<Hash>,
}

impl SortedMerkleTree {
    fn new(items: &[[u8; 32]]) -> Self {
        let mut nodes: Vec<Hash> = items
            .iter()
            .map(|item| hashv(&[LEAF_PREFIX, item.as_ref()]))
            .collect();

        let mut level_len = next_level_len(items.len());
        let mut level_start = items.len();
        let mut prev_level_len = items.len();
        let mut prev_level_start = 0;
        while level_len > 0 {
            for i in 0..level_len {
                let prev_level_idx = 2 * i;
                let lsib = nodes[prev_level_start + prev_level_idx];
                let rsib = if prev_level_idx + 1 < prev_level_len {
                    nodes[prev_level_start + prev_level_idx + 1]
                } else {
                    nodes[prev_level_start + prev_level_idx]
                };
                let hash = if lsib <= rsib {
                    hashv(&[INTERMEDIATE_PREFIX, lsib.as_ref(), rsib.as_ref()])
                } else {
                    hashv(&[INTERMEDIATE_PREFIX, rsib.as_ref(), lsib.as_ref()])
                };
                nodes.push(hash);
            }
            prev_level_start = level_start;
            prev_level_len = level_len;
            level_start += level_len;
            level_len = next_level_len(level_len);
        }

        Self {
            leaf_count: items.len(),
            nodes,
        }
    }

    fn root(&self) -> Hash {
        *self.nodes.last().expect("non-empty tree")
    }

    fn proof(&self, index: usize) -> Vec<[u8; 32]> {
        assert!(index < self.leaf_count);
        let mut level_len = self.leaf_count;
        let mut level_start = 0;
        let mut node_index = index;
        let mut proof = Vec::new();

        while level_len > 1 {
            let sibling_index = if node_index % 2 == 0 {
                if node_index + 1 < level_len {
                    node_index + 1
                } else {
                    node_index
                }
            } else {
                node_index - 1
            };
            proof.push(self.nodes[level_start + sibling_index].to_bytes());

            level_start += level_len;
            node_index /= 2;
            level_len = next_level_len(level_len);
        }
        proof
    }
}

fn next_level_len(level_len: usize) -> usize {
    if level_len <= 1 {
        0
    } else {
        (level_len + 1) / 2
    }
}

const VALIDATOR_COUNT: usize = 100;
const NATIVE_STAKE_PER_VALIDATOR: u64 = 9_000 * 1_000_000_000; // 9_000 SOL
const LST_STAKE_PER_VALIDATOR: u64 = 1_000 * 1_000_000_000; // 1_000 SOL
const TOTAL_STAKE_PER_VALIDATOR: u64 = NATIVE_STAKE_PER_VALIDATOR + LST_STAKE_PER_VALIDATOR;
const EXPECTED_TOTAL_STAKE: u64 = TOTAL_STAKE_PER_VALIDATOR * VALIDATOR_COUNT as u64;
const EXPECTED_LST_STAKE: u64 = LST_STAKE_PER_VALIDATOR * VALIDATOR_COUNT as u64; // 10%
const BASIS_POINTS_MAX: u64 = 10_000;

#[derive(Clone)]
struct ValidatorBundle {
    meta_leaf: MetaMerkleLeaf,
    stake_leaves: Vec<StakeMerkleLeaf>,
    meta_proof: Vec<[u8; 32]>,
}

fn pubkey_from_seed(seed: u64) -> Pubkey {
    let mut bytes = [0u8; 32];
    bytes[..8].copy_from_slice(&seed.to_le_bytes());
    // Keep keys non-default / distinct.
    bytes[8] = 1;
    Pubkey::new_from_array(bytes)
}

fn vote_lamports(stake: u64, bp: u64) -> u64 {
    (stake as u128)
        .checked_mul(bp as u128)
        .unwrap()
        .checked_div(BASIS_POINTS_MAX as u128)
        .unwrap() as u64
}

fn build_lst_cluster() -> (Hash, Pubkey, Vec<ValidatorBundle>) {
    // Shared LST pool withdraw authority would be remapped to this manager in
    // generate_meta_merkle_snapshot; leaves below already carry the remapped wallet.
    let lst_manager = pubkey_from_seed(2);

    let mut bundles: Vec<(MetaMerkleLeaf, Vec<StakeMerkleLeaf>)> = (0..VALIDATOR_COUNT)
        .map(|i| {
            let base = 1000 + (i as u64) * 10;
            let vote_account = pubkey_from_seed(base);
            let validator_identity = pubkey_from_seed(base + 1);
            let native_withdrawer = pubkey_from_seed(base + 2);
            let native_stake_account = pubkey_from_seed(base + 3);
            let lst_stake_account = pubkey_from_seed(base + 4);

            let mut stake_leaves = vec![
                StakeMerkleLeaf {
                    voting_wallet: native_withdrawer,
                    stake_account: native_stake_account,
                    active_stake: NATIVE_STAKE_PER_VALIDATOR,
                },
                StakeMerkleLeaf {
                    voting_wallet: lst_manager,
                    stake_account: lst_stake_account,
                    active_stake: LST_STAKE_PER_VALIDATOR,
                },
            ];
            stake_leaves.sort_by_key(|leaf| leaf.stake_account);

            let hashed: Vec<[u8; 32]> = stake_leaves
                .iter()
                .map(|leaf| leaf.hash().to_bytes())
                .collect();
            let stake_tree = SortedMerkleTree::new(&hashed);

            let meta_leaf = MetaMerkleLeaf {
                voting_wallet: validator_identity,
                vote_account,
                stake_merkle_root: stake_tree.root().to_bytes(),
                active_stake: TOTAL_STAKE_PER_VALIDATOR,
            };
            (meta_leaf, stake_leaves)
        })
        .collect();

    bundles.sort_by_key(|(leaf, _)| leaf.vote_account);

    let meta_hashed: Vec<[u8; 32]> = bundles
        .iter()
        .map(|(leaf, _)| leaf.hash().to_bytes())
        .collect();
    let meta_tree = SortedMerkleTree::new(&meta_hashed);
    let meta_root = meta_tree.root();

    let bundles = bundles
        .into_iter()
        .enumerate()
        .map(|(i, (meta_leaf, stake_leaves))| ValidatorBundle {
            meta_leaf,
            stake_leaves,
            meta_proof: meta_tree.proof(i),
        })
        .collect();

    (meta_root, lst_manager, bundles)
}

#[test]
fn lst_stake_pool_over_100_validators_is_10_percent_and_votes_all_stake() {
    let (meta_root, lst_manager, bundles) = build_lst_cluster();

    assert_eq!(bundles.len(), VALIDATOR_COUNT);

    let total_stake: u64 = bundles.iter().map(|b| b.meta_leaf.active_stake).sum();
    assert_eq!(total_stake, EXPECTED_TOTAL_STAKE);

    // Every LST leaf is attributable to the pool manager voting wallet.
    let mut lst_entries: Vec<(usize, usize)> = Vec::new();
    for (bundle_idx, bundle) in bundles.iter().enumerate() {
        assert_eq!(bundle.meta_leaf.active_stake, TOTAL_STAKE_PER_VALIDATOR);
        for (stake_idx, leaf) in bundle.stake_leaves.iter().enumerate() {
            if leaf.voting_wallet == lst_manager {
                assert_eq!(leaf.active_stake, LST_STAKE_PER_VALIDATOR);
                lst_entries.push((bundle_idx, stake_idx));
            }
        }
    }
    assert_eq!(
        lst_entries.len(),
        VALIDATOR_COUNT,
        "LST should control exactly one stake account on each of 100 validators"
    );

    let lst_total: u64 = lst_entries
        .iter()
        .map(|(b, s)| bundles[*b].stake_leaves[*s].active_stake)
        .sum();
    assert_eq!(lst_total, EXPECTED_LST_STAKE);
    assert_eq!(
        lst_total * 10,
        total_stake,
        "LST must be exactly 10% of cluster stake"
    );

    // Two-tier proof check used by cast_vote_override for every LST stake account.
    for (bundle_idx, stake_idx) in &lst_entries {
        let bundle = &bundles[*bundle_idx];
        let stake_leaf = &bundle.stake_leaves[*stake_idx];

        let stake_hashed: Vec<[u8; 32]> = bundle
            .stake_leaves
            .iter()
            .map(|leaf| leaf.hash().to_bytes())
            .collect();
        let stake_tree = SortedMerkleTree::new(&stake_hashed);
        let stake_proof = stake_tree.proof(*stake_idx);

        verify_helper(
            &stake_leaf.hash().to_bytes(),
            &stake_proof,
            Hash::from(bundle.meta_leaf.stake_merkle_root),
        )
        .expect("LST stake merkle proof must verify");

        verify_helper(
            &bundle.meta_leaf.hash().to_bytes(),
            &bundle.meta_proof,
            meta_root,
        )
        .expect("validator meta merkle proof must verify");
    }

    // Path A tally simulation:
    // 1) validators vote 100% FOR with full snapshotted stake
    // 2) LST manager overrides 100% AGAINST on every pool stake account
    // Result: 90% FOR + 10% AGAINST, no minted/dropped weight.
    let mut for_votes = 0u64;
    let mut against_votes = 0u64;

    for bundle in &bundles {
        for_votes = for_votes
            .checked_add(vote_lamports(
                bundle.meta_leaf.active_stake,
                BASIS_POINTS_MAX,
            ))
            .unwrap();
    }
    assert_eq!(for_votes, EXPECTED_TOTAL_STAKE);

    let mut override_lamports = 0u64;
    for (bundle_idx, stake_idx) in &lst_entries {
        let stake = bundles[*bundle_idx].stake_leaves[*stake_idx].active_stake;
        for_votes = for_votes
            .checked_sub(vote_lamports(stake, BASIS_POINTS_MAX))
            .unwrap();
        against_votes = against_votes
            .checked_add(vote_lamports(stake, BASIS_POINTS_MAX))
            .unwrap();
        override_lamports = override_lamports.checked_add(stake).unwrap();
    }

    assert_eq!(override_lamports, EXPECTED_LST_STAKE);
    assert_eq!(for_votes, EXPECTED_TOTAL_STAKE - EXPECTED_LST_STAKE);
    assert_eq!(against_votes, EXPECTED_LST_STAKE);
    assert_eq!(for_votes + against_votes, EXPECTED_TOTAL_STAKE);
    assert_eq!(
        against_votes * 10,
        EXPECTED_TOTAL_STAKE,
        "LST voting all its stake should move exactly 10% of cluster weight"
    );
}
