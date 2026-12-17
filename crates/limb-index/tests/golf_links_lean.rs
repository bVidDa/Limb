use limb_codec::lambda::{blc_bit_len, parse_lam};
use limb_codec::{lid, Rank};
use limb_index::golf::{expand_au, expand_blc_let, golf_rank, golf_tree, GolfConfig, Metric};
use num_bigint::BigUint;
use std::io::Write;
use std::path::PathBuf;
use std::process::{Command, Stdio};

fn lean_verifier() -> Option<PathBuf> {
    let manifest = PathBuf::from(env!("CARGO_MANIFEST_DIR"));
    let root = manifest.parent().unwrap().parent().unwrap();
    let exe = root.join("target").join("lean").join(if cfg!(windows) {
        "limb_verify.exe"
    } else {
        "limb_verify"
    });
    if exe.exists() {
        return Some(exe);
    }
    if std::env::var_os("LIMB_REQUIRE_LEAN").is_some() {
        panic!("expected Lean verifier at {}", exe.display());
    }
    None
}

fn verify_links_lean(certs: &[String]) -> Option<String> {
    assert!(!certs.is_empty(), "must pass at least one certificate");
    let mut max_id = BigUint::from(0u8);
    let mut payload = String::new();
    for line in certs {
        let parts: Vec<&str> = line.split_whitespace().collect();
        assert_eq!(parts.len(), 4, "expected 4-field Links.lean line: {line}");
        let n = BigUint::parse_bytes(parts[0].as_bytes(), 10).expect("valid Nat n");
        let m = BigUint::parse_bytes(parts[1].as_bytes(), 10).expect("valid Nat m");
        assert_ne!(n, m, "self-link forbidden by Links.lean: {line}");
        if n > max_id {
            max_id = n;
        }
        if m > max_id {
            max_id = m;
        }
        payload.push_str(line);
        payload.push('\n');
    }
    let Some(exe) = lean_verifier() else {
        eprintln!("skipping live Lean Links verification: limb_verify not built");
        return None;
    };
    let limit = max_id + 1u8;
    let mut child = Command::new(exe)
        .args(["links", "-", &certs.len().to_string(), &limit.to_string()])
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .expect("spawn limb_verify");
    child
        .stdin
        .as_mut()
        .unwrap()
        .write_all(payload.as_bytes())
        .unwrap();
    let out = child.wait_with_output().expect("wait limb_verify");
    let stdout = String::from_utf8_lossy(&out.stdout).into_owned();
    let stderr = String::from_utf8_lossy(&out.stderr).into_owned();
    assert!(
        out.status.success(),
        "Lean verifier rejected link(s):\n{payload}\nstdout: {stdout}\nstderr: {stderr}"
    );
    assert!(
        stdout.contains("Lean 4.37.0 verified:"),
        "unexpected Lean verifier output: {stdout}"
    );
    Some(stdout)
}

#[test]
fn golf_lid_13_and_11022_verified_by_lean() {
    let mut certs = Vec::new();

    // LID 13 reduces in 2 steps to LID 0 (I = \a. a, 4 BLC bits)
    let cfg_blc = GolfConfig::default();
    let r13 = golf_rank(&Rank::Small(13), &cfg_blc).unwrap();
    assert_eq!(r13.best_rank, Rank::Small(0));
    assert!(r13.blc_after < r13.blc_before);
    let cert13 = r13.link.expect("LID 13 must emit certified link");
    certs.push(cert13);

    // LID 11022 is a normal form; meet-in-the-middle synthesis finds LID 6273 (6273 -r,r-> 11022)
    let cfg_lid = GolfConfig {
        metric: Metric::Lid,
        synth_stop: 7_000,
        ..GolfConfig::default()
    };
    let r11022 = golf_rank(&Rank::Small(11_022), &cfg_lid).unwrap();
    assert_eq!(
        r11022.best_rank,
        Rank::Small(6_273),
        "expected meet-in-the-middle witness 6273 for LID 11022, got {:?}",
        r11022.best_rank
    );
    let cert11022 = r11022.link.expect("LID 11022 must emit certified link");
    assert_eq!(cert11022, "11022 6273 - r,r");
    certs.push(cert11022);

    // Divergent term LID 5293 reduces to Omega (LID 441)
    let r5293 = golf_rank(&Rank::Small(5_293), &cfg_blc).unwrap();
    assert_eq!(r5293.best_rank, Rank::Small(441));
    certs.push(r5293.link.expect("LID 5293 must emit certified link"));

    if let Some(out) = verify_links_lean(&certs) {
        assert!(out.contains("verified: 3 links"), "{out}");
    }
}

#[test]
fn golf_repeated_subterm_over_128_bits_verified_by_lean() {
    // Construct a >128-bit normal-form term with a repeated 30-bit closed subterm (Y-like / S-like).
    // Note: tree depth stays well below Lean's readTerm fuel (64), while BLC bit length > 140 bits
    // and LID rank is > 128 bits (`Rank::Big`).
    let repeated = "(\\a b c. a c (b c) (a b c))";
    let src = format!("\\u v. u ({repeated}) ({repeated}) (v ({repeated}) ({repeated}))");
    let tree = parse_lam(&src).unwrap();
    let bits_before = blc_bit_len(&tree);
    assert!(
        bits_before > 128,
        "expected >128 BLC bits, got {bits_before}"
    );
    let rank_before = lid::encode(&tree, 0).unwrap();
    assert!(
        rank_before.to_biguint().bits() > 128,
        "expected >128-bit LID rank, got {} bits",
        rank_before.to_biguint().bits()
    );

    // Direct let-sharing helper shrinks BLC bits
    let (expanded, rev_path) = expand_blc_let(&tree, 8).expect("let-sharing should shrink term");
    assert!(
        blc_bit_len(&expanded) < bits_before,
        "expected smaller BLC: {} < {bits_before}",
        blc_bit_len(&expanded)
    );
    assert_ne!(rev_path, "-");

    // Full golf_tree pipeline produces a Lean-verified certificate for this >128-bit term
    let cfg = GolfConfig {
        metric: Metric::Blc,
        synth_stop: 0,
        ..GolfConfig::default()
    };
    let res = golf_tree(&tree, &cfg).unwrap();
    assert!(
        res.blc_after < res.blc_before,
        "golf should shrink >128-bit repeated term: {} -> {}",
        res.blc_before,
        res.blc_after
    );
    let cert = res.link.expect("must emit Links.lean certificate");
    if let Some(out) = verify_links_lean(&[cert]) {
        assert!(out.contains("verified: 1 links"), "{out}");
    }
}

#[test]
fn golf_anti_unification_verified_by_lean() {
    // Two structurally identical large templates differing only at one argument slot (x vs y).
    let t_a = "(\\p q r. p q (q r) (p r (q p)) x)";
    let t_b = "(\\p q r. p q (q r) (p r (q p)) y)";
    let src = format!("\\x y. {t_a} ({t_b})");
    let tree = parse_lam(&src).unwrap();

    let (au_tree, au_path) = expand_au(&tree).expect("anti-unification should shrink term");
    assert!(
        blc_bit_len(&au_tree) < blc_bit_len(&tree),
        "AU should save BLC bits: {} -> {}",
        blc_bit_len(&tree),
        blc_bit_len(&au_tree)
    );
    assert!(
        au_path.contains(','),
        "expected multi-step witness: {au_path}"
    );

    let cfg = GolfConfig {
        metric: Metric::Blc,
        enable_au: true,
        let_rounds: 0,
        synth_stop: 0,
        ..GolfConfig::default()
    };
    let res = golf_tree(&tree, &cfg).unwrap();
    assert!(res.blc_after < res.blc_before);
    let cert = res.link.expect("AU compression must emit certified link");
    if let Some(out) = verify_links_lean(&[cert]) {
        assert!(out.contains("verified: 1 links"), "{out}");
    }
}

#[test]
fn golf_never_performs_eta_conversion() {
    // `\f x. f x` (Church 1) is eta-convertible to `I = \f. f`, but NOT beta-convertible!
    // Similarly `\a b c. a b c` and `\f. \x. f x` must NEVER shrink via eta.
    let cfg = GolfConfig {
        metric: Metric::Blc,
        enable_au: true,
        synth_stop: 8_192,
        ..GolfConfig::default()
    };
    for src in ["\\f x. f x", "\\f. \\x. f x", "\\a b c. a b c"] {
        let tree = parse_lam(src).unwrap();
        let res = golf_tree(&tree, &cfg).unwrap();
        assert_eq!(
            res.best_tree, tree,
            "SACRED INVARIANT VIOLATED: eta-like compression on {src}"
        );
        assert!(
            res.link.is_none(),
            "no pure-beta compression exists for {src}, got {:?}",
            res.link
        );
    }

    // Even under Metric::Lid or Metric::Nodes, `\f x. f x` cannot shrink to `I` (LID 0)
    for metric in [Metric::Lid, Metric::Nodes] {
        let tree = parse_lam("\\f x. f x").unwrap();
        let res = golf_tree(
            &tree,
            &GolfConfig {
                metric,
                enable_au: true,
                synth_stop: 8_192,
                ..GolfConfig::default()
            },
        )
        .unwrap();
        assert_ne!(res.best_rank, Rank::Small(0));
        if let Some(cert) = res.link {
            verify_links_lean(&[cert]);
        }
    }
}
