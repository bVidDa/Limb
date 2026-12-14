//! Unit tests for `counter_marks` (`Tag G` / `Tag P`) and `ind_schemes` (`IH` / `IR`).

use limb_codec::{blc, lid};
use limb_prove::counter_marks::{find_counter_mark, find_counter_mark_nodes, CounterMarkKind};
use limb_prove::ind_schemes::{find_ind_scheme, find_ind_scheme_nodes, IndMode};

#[test]
fn proves_five_open_counter_mark_lids_automatically() {
    for (n, line) in [
        (25_618_473u64, "G 25618473 - 0 0 sum"),
        (57_957_561, "G 57957561 - 0 0 mid"),
        (48_622_065, "P 48622065 r 0 0 max"),
        (64_829_493, "P 64829493 - 0 0 max"),
    ] {
        assert_eq!(find_counter_mark(n).unwrap().format_lean(), line);
    }
    let c5 = find_counter_mark(84_157_737).unwrap();
    assert!(matches!(c5.kind, CounterMarkKind::Pushdown { .. }));
    assert!(c5.format_blc("0010").starts_with("BC P 0010 "));
    let mut tree = Vec::new();
    lid::decode(57_957_561, 0, &mut tree).unwrap();
    assert_eq!(
        find_counter_mark_nodes(&tree).unwrap().format_blc("0010"),
        "BC G 0010 - 0 0 mid"
    );
    for n in [0u64, 1, 2, 13, 17, 21_185, 951_705] {
        assert!(find_counter_mark(n).is_none(), "must reject LID {n}");
    }
}

#[test]
fn proves_inductive_schemes_automatically() {
    for n in [140_067_405u64, 168_008_265] {
        let c = find_ind_scheme(n).unwrap();
        assert_eq!(c.mode, IndMode::H);
        assert!(c.format_lean().starts_with(&format!("IH {n} ")));
        assert!(c.format_blc("0010").starts_with("BInd H 0010 "));
    }
    let mut tree = Vec::new();
    lid::decode(140_067_405, 0, &mut tree).unwrap();
    assert!(find_ind_scheme_nodes(&tree)
        .unwrap()
        .format_blc("0010")
        .starts_with("BInd H 0010 "));
    // (\a.\b. a a) (\a.\b. a a) exercises root-recurrence mode `IndMode::R`.
    let r_tree = blc::parse_blc("01000001110110000001110110").unwrap();
    assert_eq!(find_ind_scheme_nodes(&r_tree).unwrap().mode, IndMode::R);
    for n in [0u64, 1, 2, 13, 17, 21_185] {
        assert!(find_ind_scheme(n).is_none(), "must reject LID {n}");
    }
}
