use limb_eval::grammar::SizeRank;
use num_bigint::BigUint;
use std::collections::{BTreeSet, HashSet};

#[test]
fn materialized_ranks_preserve_low_bits_and_match_symbolic_towers() {
    for k in [1_048_576, 1_048_577, 1_048_639, 1_048_640] {
        let n = BigUint::from(1u8) << (k as usize);
        let x = SizeRank::from_exact(&n + 4u8);
        let y = SizeRank::from_exact(&n + 2u8);
        let tower = SizeRank::from_exp_tower(1, k, 1);
        assert!(x > y && x > tower && tower < x);
        assert_eq!(y, tower);
        assert!(matches!(x, SizeRank::Exact(_)));
        assert_eq!(
            BTreeSet::from([tower.clone(), y.clone(), x.clone()]).len(),
            2
        );
        assert_eq!(HashSet::from([tower, y, x]).len(), 2);
    }
}

#[test]
fn rank_comparison_handles_offset_carry_and_far_apart_exponents() {
    let k = 1_048_577;
    let n = BigUint::from(1u8) << (k as usize);
    let tail = BigUint::from(u64::MAX) << 1usize;
    let bound = SizeRank::from_exp_tower(1, k, u64::MAX);
    assert_eq!(bound, SizeRank::from_exact(&n + &tail));
    assert!(SizeRank::from_exact(&n + &tail - 1u8) < bound);
    for bit in [65, 128, 515, k - 1] {
        assert!(SizeRank::from_exact(&n + (BigUint::from(1u8) << (bit as usize))) > bound);
    }
    let next = SizeRank::from_exact(&n << 1usize);
    assert!(next > bound);
    assert!(next < SizeRank::from_exp_tower(1, u64::MAX, 0));
    assert!(next < SizeRank::from_exp_tower(2, 64, 0));
    assert_eq!(
        SizeRank::from_hyper(0, u64::MAX, 0),
        SizeRank::from_exact(tail)
    );
}

#[test]
fn raw_mixed_representations_obey_eq_ord_and_hash() {
    let a = SizeRank::ExpTower {
        height: 0,
        top: 2,
        dead_lams: 2,
    };
    let b = SizeRank::ExpTower {
        height: 1,
        top: 1,
        dead_lams: 2,
    };
    let c = SizeRank::from_exact(BigUint::from(6u8));
    assert_eq!(a, b);
    assert_eq!(a, c);
    assert_eq!(b, c);
    assert_eq!(HashSet::from([a, b, c]).len(), 1);
}
