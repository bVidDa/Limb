//! Wave-2 integration tests for `EndoClasses` v4 (`ClsUnion` + `IterCycle`) and pure-β
//! Barendregt η-postponement (`EtaPostpone` / `BEta`).

use limb_codec::{blc, lid, Rank};
use limb_prove::endo_classes::{prove_endo_blc, prove_endo_fast_blc};
use limb_prove::eta_postpone::{eta_candidates, eta_reduce_all, find_eta_div_blc};
use limb_prove::rates::{find_rate_nodes, RateCert};
use std::time::Instant;

const BLC_3703063497: &str = "0100010101101010100001100001100000011100111010";
const BLC_3703063689: &str = "0100011001011010100001100001100000011100111010";
// LID 38567830545: (\a. a a) (\a b. a (\c. a (a (\d. c) c)) b)
const BLC_38567830545: &str = "0100011010000001011100001111001011110001101010";
const BLC_OMEGA: &str = "010001101000011010";
const BLC_ID: &str = "0010";
const BLC_C2_C2: &str = "0100000111001110100000011100111010";
const BLC_523469097: &str = "010001101000011000011100000011100111001111010";
const BLC_558284841: &str = "010001101000011000011100111001100000011110001110";

fn format_ba_blc(bits: &str, rc: &RateCert) -> String {
    let pre = if rc.pre.is_empty() {
        "-".to_owned()
    } else {
        rc.pre.join(",")
    };
    format!(
        "BA {bits} {pre} {} {} {} {} {}",
        rc.lams, rc.extra, rc.p, rc.a, rc.b
    )
}

#[test]
fn endo_v4_closes_both_blc46_normalizers_fast() {
    for (name, lid_expected, bits) in [
        ("3703063497", 3_703_063_497u64, BLC_3703063497),
        ("3703063689", 3_703_063_689u64, BLC_3703063689),
    ] {
        let nodes = blc::parse_blc(bits).unwrap();
        assert_eq!(lid::encode(&nodes, 0), Some(Rank::Small(lid_expected)));
        let t0 = Instant::now();
        let proof = prove_endo_fast_blc(bits)
            .unwrap_or_else(|| panic!("EndoClasses v4 fast failed on {name}"));
        let dt = t0.elapsed();
        assert!(
            proof.cert.wire.starts_with(&format!("BEndo {bits} ")),
            "bad wire header for {name}"
        );
        assert!(
            proof.cert.wire.contains(" | ") && proof.cert.wire.contains(" aur "),
            "expected ClsUnion + aur step in {name} cert: {}",
            proof.cert.wire
        );
        assert!(
            dt.as_millis() < 50,
            "{name} took {dt:?} (expected < 5 ms in release, < 50 ms in fast-test)"
        );
        eprintln!("{name} ({dt:?}): {}", proof.cert.wire);
    }
}

#[test]
fn endo_v4_rejects_omega() {
    assert!(prove_endo_fast_blc(BLC_OMEGA).is_none());
    assert!(prove_endo_blc(BLC_OMEGA).is_none());
}

#[test]
fn eta_postpone_closes_38567830545_via_ba() {
    let nodes = blc::parse_blc(BLC_38567830545).unwrap();
    assert_eq!(lid::encode(&nodes, 0), Some(Rank::Small(38_567_830_545)));

    let reduced = eta_reduce_all(&nodes).expect("38567830545 should eta-reduce");
    let inner_blc = blc::format_blc(&reduced).unwrap();
    assert_eq!(inner_blc.len(), 37, "expected 37-bit core, got {inner_blc}");
    eprintln!("38567830545 -> 37b core: {inner_blc}");

    let cert = find_eta_div_blc(BLC_38567830545, 4, |u_nodes, u_bits| {
        let rc = find_rate_nodes(u_nodes, 6)?;
        Some(format_ba_blc(u_bits, &rc))
    })
    .expect("BEta + BA must close 38567830545");

    assert_eq!(cert.pre_k, 0);
    assert_eq!(cert.inner_blc, inner_blc);
    assert!(
        cert.format_wire()
            .starts_with(&format!("BEta {BLC_38567830545} 0 BA {inner_blc} ")),
        "unexpected wire: {}",
        cert.format_wire()
    );
    eprintln!("BEta cert: {}", cert.format_wire());
}

#[test]
fn eta_postpone_zero_false_positives_on_normalizers_and_omega() {
    for (name, bits) in [
        ("I", BLC_ID),
        ("c2 c2", BLC_C2_C2),
        ("523469097", BLC_523469097),
        ("558284841", BLC_558284841),
        ("3703063497", BLC_3703063497),
        ("3703063689", BLC_3703063689),
    ] {
        let cert = find_eta_div_blc(bits, 4, |u_nodes, u_bits| {
            let rc = find_rate_nodes(u_nodes, 6)?;
            Some(format_ba_blc(u_bits, &rc))
        });
        assert!(cert.is_none(), "false positive BEta on normalizer {name}");
    }
    let om = blc::parse_blc(BLC_OMEGA).unwrap();
    assert!(eta_reduce_all(&om).is_none());
    assert!(eta_candidates(&om, 4).is_empty());
}
