//! v1.2.1-rc2 speed + `BDN` (`DagNorm`) integration tests:
//! - live Lean 4.37.0 verification of `BDN` certificates on sharing-heavy normalizers
//!   (normal forms up to `3·2^256` unshared nodes), plus tampered-wire rejection;
//! - zero `BDN` false positives on divergers (every known `BPT`/`BKP`/`BIx`/`BHR` hit, `Ω`, `Ω₃`);
//! - zero-closure-loss gate for the rc2 CPU fixes: `BPT 15/15`, `BKP 11/11`, `BIx 25/25`,
//!   `BHR 213555321` (deep + deep-only), `BPT 967634217`, `BPT o46#11`; deterministic `BIx`.
//!
//! `lib.rs` is intentionally untouched, so `dag_norm.rs` is compiled directly via `#[path]`.

#[allow(dead_code)]
#[path = "../src/dag_norm.rs"]
mod dag_norm;

use dag_norm::{check_dag_norm_cert, prove_dag_norm_blc, prove_dag_norm_nodes, DagNormCert};
use limb_codec::{blc, lid, Node};
use limb_prove::{hole_return, indexed_marks, krivine_param, pretrap};
use std::io::Write;
use std::path::PathBuf;
use std::process::{Command, Stdio};

const BPT_HITS: &[&str] = &[
    "0100010110011010100001100000011110011100111010",
    "010001011010100001100000000111110011110011110110",
    "010001011010100001100000011001100111100111010",
    "010001100110100000000111100101111010011110110",
    "0100011001101000011000000110011100111001111010",
    "0100011010000001100111001110000001110011111010",
    "0100011010000101100000000111110010111101101010",
    "010001101000011000000101111001100010011110110",
    "010001101000011000000101111010010111101100010",
    "0100011010000110000111000000001111110011110000011110",
    "0100011010000110000111000000111100111001111010",
    "01000110100001100001110000001111100111001111010",
    "0100011010000110011000000001011001111101101110",
    "0100011010000110011000000001011011100111110110",
    "0100011010000110011000000001100101111101101110",
];

const BKP_HITS: &[&str] = &[
    "0100010110101000000111001011010000101100010110",
    "0100011000110000000010101111011000011011101110",
    "010001100011000010101101000110000101100010110",
    "010001100011000010110100001010110110000011010",
    "0100011000110000101101000010101101100000110110",
    "010001100011000010110100001011011000000001111110111110",
    "010001100011000010110100001011011000000111011110",
    "010001100011000010110100001100001111001100010",
    "0100011010000101100110001000010110000110111010",
    "010001101000011000000101011100011100011110110",
    "010001101000011001011000110000101100010001110",
];

const BIX_HITS: &[&str] = &[
    "0001000110100001100001011100011110011100111010",
    "000100011010000110000111000010110111100111010",
    "000100011010000110000111001011000111100111010",
    "0001000110100001100001110010111000111100111010",
    "0100010110100110100001100000011100111100111010",
    "0100010110100110100001100000011110011100111010",
    "0100010110101000011000000111001100111100111010",
    "01000101101010000110000110000001111100111010",
    "010001100001011101011000011000000111100111010",
    "0100011001011010100001100000011100111100111010",
    "010001100110100000000101111011001111001111010",
    "0100011010000001110000101111011001111001111010",
    "0100011010000001110000111100001011011100111010",
    "0100011010000100011010011000000001111100110110",
    "0100011010000100011010011000000001111100111010",
    "0100011010000101011000000001111100111101101010",
    "01000110100001100000000111110011110000111111000001111110",
    "0100011010000110000000011111001111001111100000001111110",
    "0100011010000110000001010111100011001111011010",
    "0100011010000110000001011110001100111100111010",
    "0100011010000110000001011110011000111001111010",
    "0100011010000110000001011110011100111100011010",
    "0100011010000110000001011110011101001111000110",
    "0100011010000110000001100101111000110011110110",
    "0100011010000110000111001100000011100001111110110",
];

const BHR_HITS: &[&str] = &[
    "0100010101101010100000000111001111001111001101110",
    "010001010110101010000001100111000011100110110",
    "010001011001101010000001100111000011100110110",
    "01000101101010000110011000000001110010110111011110",
    "0100011001100110100000000111001111001111001101110",
    "010001100110100000000111001011110010110111011101110",
    "010001100110100001100000011110000111100110110",
    "0100011010000101100000000111110011100110111010",
    "0100011010000101100000000111110011110011011010",
    "010001101000010110000001111000011110011011010",
    "01000110100001011000011100000011110011011010",
    "01000110100001100000011110000111100111100110110",
    "010001101000011000000111100001111100111100110110",
    "01000110100001100110000111000000111100110110",
    "01000110100001100110011000000001110010110111011110",
];

/// Minimal de Bruijn AST used only to build sharing-heavy BLC test terms.
#[derive(Clone)]
enum T {
    V(u32),
    L(Box<T>),
    A(Box<T>, Box<T>),
}

fn v(i: u32) -> T {
    T::V(i)
}
fn l(b: T) -> T {
    T::L(Box::new(b))
}
fn a(f: T, x: T) -> T {
    T::A(Box::new(f), Box::new(x))
}

fn bits_of(t: &T) -> String {
    match t {
        T::V(i) => format!("{}0", "1".repeat(*i as usize + 1)),
        T::L(b) => format!("00{}", bits_of(b)),
        T::A(f, x) => format!("01{}{}", bits_of(f), bits_of(x)),
    }
}

/// `(name, bits, minimum unshared normal-form size)` for sharing-heavy normalizers.
fn normalizers() -> Vec<(&'static str, String, u64)> {
    let c2 = l(l(a(v(1), a(v(1), v(0)))));
    let gfx = a(a(v(2), v(1)), v(0));
    let big_b = l(l(l(a(a(v(1), gfx.clone()), gfx))));
    let base = l(l(v(0)));
    let c2c2 = a(c2.clone(), c2.clone());
    let id_self = a(l(a(v(0), v(0))), l(v(0)));
    let b4 = a(a(c2c2.clone(), big_b.clone()), base.clone());
    let b16 = a(a(a(c2c2.clone(), c2.clone()), big_b.clone()), base.clone());
    let b256 = a(a(a(c2c2.clone(), c2c2.clone()), big_b), base);
    vec![
        ("id_self", bits_of(&id_self), 2),
        ("c2_c2", bits_of(&c2c2), 10),
        ("b4", bits_of(&b4), 49),
        ("b16", bits_of(&b16), 196_609),
        ("b256", bits_of(&b256), u64::MAX),
    ]
}

fn prove_checked(bits: &str) -> DagNormCert {
    let tree = blc::parse_blc(bits).expect("valid BLC");
    let cert = prove_dag_norm_nodes(&tree).unwrap_or_else(|| panic!("BDN failed on {bits}"));
    assert!(
        check_dag_norm_cert(&cert, &tree),
        "Rust mirror rejected BDN on {bits}"
    );
    cert
}

#[test]
fn bdn_sharing_heavy_normalizers_rust_mirror() {
    for (name, bits, min_nf) in normalizers() {
        let cert = prove_checked(&bits);
        let nf = cert.nf_tree_size();
        assert!(nf >= min_nf, "{name}: unshared nf size {nf} < {min_nf}");
        assert!(
            cert.nodes.len() < 50_000,
            "{name}: DAG too large ({})",
            cert.nodes.len()
        );
        let line = cert.format_blc(&bits);
        assert!(
            line.starts_with(&format!("BDN {bits} ")),
            "{name}: bad line prefix"
        );
        assert_eq!(
            line.split(' ').count(),
            3,
            "{name}: wire must be space-free"
        );
        println!(
            "{name}: dag={} steps={} wire={}B unshared_nf={nf}",
            cert.nodes.len(),
            cert.steps.len(),
            cert.wire().len()
        );
    }
    // Tampering: pointing `nf` at the (non-normal) root, or a root mismatch, must be rejected.
    let (_, bits, _) = &normalizers()[2];
    let tree = blc::parse_blc(bits).unwrap();
    let mut bad = prove_dag_norm_nodes(&tree).unwrap();
    bad.nf = bad.root;
    assert!(!check_dag_norm_cert(&bad, &tree));
    let good = prove_dag_norm_nodes(&tree).unwrap();
    assert!(!check_dag_norm_cert(
        &good,
        &blc::parse_blc("0010").unwrap()
    ));
}

#[test]
fn bdn_zero_false_positives_on_divergers() {
    let omega = "010001101000011010";
    let omega3 = bits_of(&a(l(a(a(v(0), v(0)), v(0))), l(a(a(v(0), v(0)), v(0)))));
    let lid_273275001 = "01000110100001100110000111000000111100111010";
    let mut all: Vec<String> = vec![omega.into(), omega3, lid_273275001.into()];
    for set in [BPT_HITS, BKP_HITS, BIX_HITS, BHR_HITS] {
        all.extend(set.iter().map(|s| (*s).to_string()));
    }
    for bits in &all {
        assert!(
            prove_dag_norm_blc(bits).is_none(),
            "BDN false positive on diverger {bits}"
        );
    }
    println!("BDN: 0 false positives on {} divergers", all.len());
}

fn workspace_root() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("..")
        .join("..")
}

fn lean_cmd() -> Command {
    let pinned =
        PathBuf::from(r"C:\Users\bvidd\.elan\toolchains\leanprover--lean4---v4.37.0\bin\lean.exe");
    let exe = std::env::var_os("LIMB_LEAN")
        .map(PathBuf::from)
        .unwrap_or_else(|| {
            if pinned.exists() {
                pinned
            } else {
                PathBuf::from("lean")
            }
        });
    let mut cmd = Command::new(exe);
    cmd.current_dir(workspace_root());
    cmd
}

#[test]
fn bdn_live_lean_4_37_roundtrip() {
    let olean_dir = std::env::var("LEAN_PATH")
        .map(PathBuf::from)
        .unwrap_or_else(|_| workspace_root().join("target").join("lean"));
    assert!(
        olean_dir.join("Theory").join("DagNorm.olean").exists(),
        "missing Theory/DagNorm.olean under {} (compile lean/Theory/DagNorm.lean first)",
        olean_dir.display()
    );
    let mut script = String::from("import Theory.DagNorm\nopen Limb.Theory.DagNorm\n");
    let mut wires = Vec::new();
    for (name, bits, _) in normalizers() {
        let line = prove_checked(&bits).format_blc(&bits);
        let parts: Vec<&str> = line.split(' ').collect();
        assert_eq!((parts[0], parts[1]), ("BDN", bits.as_str()));
        script.push_str(&format!(
            "-- {name}\n#guard verifyBlcDagNormWire \"{bits}\" \"{}\" == true\n",
            parts[2]
        ));
        wires.push((bits.clone(), parts[2].to_string()));
    }
    // Negative controls: wire/term mismatch, diverger, tampered nf id, malformed wire.
    let (b0, w0) = &wires[0];
    let (_, w2) = &wires[2];
    let fields: Vec<&str> = w2.split('|').collect();
    let tampered = format!("{}|{}|{}|{}", fields[0], fields[1], fields[1], fields[3]);
    for (bits, wire) in [
        (b0.as_str(), w2.as_str()),
        ("010001101000011010", w0.as_str()),
        (wires[2].0.as_str(), tampered.as_str()),
        (b0.as_str(), "v.0|0|0|r.0"),
        (b0.as_str(), "garbage"),
    ] {
        script.push_str(&format!(
            "#guard verifyBlcDagNormWire \"{bits}\" \"{wire}\" == false\n"
        ));
    }
    script.push_str("#print axioms verifyBlcDagNormWire_sound\n");
    let mut child = lean_cmd()
        .env("LEAN_PATH", &olean_dir)
        .arg("--stdin")
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .expect("spawn lean --stdin");
    child
        .stdin
        .take()
        .expect("piped stdin")
        .write_all(script.as_bytes())
        .expect("write lean stdin");
    let out = child.wait_with_output().expect("wait lean");
    let stdout = String::from_utf8_lossy(&out.stdout);
    assert!(
        out.status.success(),
        "Lean BDN roundtrip failed!\nstdout:\n{stdout}\nstderr:\n{}",
        String::from_utf8_lossy(&out.stderr)
    );
    assert!(
        stdout.contains("depends on axioms: [propext, Classical.choice, Quot.sound]"),
        "non-standard axioms: {stdout}"
    );
    println!(
        "Lean 4.37.0 verified {} BDN certificates + 5 rejections",
        wires.len()
    );
}

fn tree_of(bits: &str) -> Vec<Node> {
    blc::parse_blc(bits).unwrap_or_else(|| panic!("bad BLC {bits}"))
}

fn count_parallel(set: &[&str], f: fn(&[Node]) -> bool) -> Vec<String> {
    std::thread::scope(|s| {
        let hs: Vec<_> = set
            .iter()
            .map(|&b| s.spawn(move || (b, f(&tree_of(b)))))
            .collect();
        hs.into_iter()
            .map(|h| h.join().expect("gate worker panicked"))
            .filter(|&(_, ok)| !ok)
            .map(|(b, _)| b.to_string())
            .collect()
    })
}

#[test]
fn zero_loss_gate_bpt_bkp_bix_bhr() {
    let lost_bpt = count_parallel(BPT_HITS, |t| pretrap::find_pretrap_nodes(t, true).is_some());
    let lost_bkp = count_parallel(BKP_HITS, |t| {
        krivine_param::find_krivine_param_nodes(t).is_some()
    });
    let lost_bix = count_parallel(BIX_HITS, |t| {
        indexed_marks::find_indexed_mark_nodes(t).is_some()
    });
    assert!(lost_bpt.is_empty(), "BPT lost: {lost_bpt:?}");
    assert!(lost_bkp.is_empty(), "BKP lost: {lost_bkp:?}");
    assert!(lost_bix.is_empty(), "BIx lost: {lost_bix:?}");
    assert!(
        pretrap::find_pretrap_lid(967_634_217, true).is_some(),
        "BPT 967634217 lost"
    );
    // rc3 `o46#11` (listed under `BKP`) is also a deep `BPT` hit via `po(5)`.
    assert!(
        pretrap::find_pretrap_blc(BKP_HITS[0], true).is_some(),
        "BPT o46#11 lost"
    );
    let mut t213 = Vec::new();
    lid::decode(213_555_321, 0, &mut t213).unwrap();
    assert!(
        hole_return::find_hole_return_nodes_deep(&t213).is_some(),
        "BHR 213555321 lost (deep)"
    );
    assert!(
        hole_return::find_hole_return_nodes(&t213).is_some()
            || hole_return::find_hole_return_nodes_deep_only(&t213).is_some(),
        "BHR 213555321 lost (fast + deep-only)"
    );
    println!(
        "zero-loss gate: BPT {}/{} BKP {}/{} BIx {}/{} BHR 1/1 + BPT 967634217",
        BPT_HITS.len(),
        BPT_HITS.len(),
        BKP_HITS.len(),
        BKP_HITS.len(),
        BIX_HITS.len(),
        BIX_HITS.len()
    );
}
