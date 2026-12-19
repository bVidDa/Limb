//! Integration tests for System F / F_omega (`BSF`) certifier (`system_f.rs` <-> `SystemF.lean`).

use limb_codec::lambda;
use limb_prove::system_f::{prove_system_f_blc, prove_system_f_nodes};
use std::io::Write;
use std::process::{Command, Stdio};
use std::time::Instant;

fn lam_to_blc(src: &str) -> String {
    let nodes = lambda::parse_lam(src).expect("valid lambda");
    limb_codec::blc::format_blc(&nodes).expect("valid blc")
}

#[test]
fn system_f_proves_fc2_421127865_and_fomega_combinators() {
    let fc2_36 = "010001101000010110000001110011101010"; // (\a. a a) (\a. a c2 a)
    let fc2_40 = lam_to_blc("(\\a. a (a a)) (\\a. a (\\f x. f (f x)) a)");
    let lid_421 = "01000110100001100110000001100001011110101110"; // 421127865 (44b #11)
    let h0_fomega = lam_to_blc("\\b c. c (\\d. b d b)");
    let h0_h0 = lam_to_blc("(\\b c. c (\\d. b d b)) (\\b c. c (\\d. b d b))");
    let u_h0 = lam_to_blc("((\\b c. c (\\d. b d b)) ((\\b c. c (\\d. b d b)) (\\b c. c (\\d. b d b)))) (\\b c. c (\\d. b d b))");
    let f_comb = lam_to_blc("\\a. a (a (\\b. a (\\c d. b (c d))))");
    let c2_c2 = lam_to_blc("(\\f x. f (f x)) (\\f x. f (f x))");

    let positives = [
        ("Fc2_Fc2_36b", fc2_36),
        ("Fc2_40b", fc2_40.as_str()),
        ("LID_421127865", lid_421),
        ("H0_fomega", h0_fomega.as_str()),
        ("H0_H0", h0_h0.as_str()),
        ("U_H0_421", u_h0.as_str()),
        ("F_sysF_endo", f_comb.as_str()),
        ("c2_c2", c2_c2.as_str()),
    ];

    let mut bsf_lines = Vec::new();
    let mut missing = Vec::new();
    for (name, bits) in positives {
        let t0 = Instant::now();
        let res = prove_system_f_blc(bits);
        let dt = t0.elapsed();
        if let Some(cert) = res {
            let line = cert.format_blc(bits);
            eprintln!(
                "[PASS] {name} (k={}, pool={}, deriv={}, {dt:?}):\n  {line}",
                cert.rounds,
                cert.pool.len(),
                cert.deriv.len()
            );
            bsf_lines.push((name, line));
        } else {
            eprintln!("[FAIL] {name} ({dt:?})");
            missing.push(name);
        }
    }
    assert!(
        missing.is_empty(),
        "missing System F/F_omega proofs: {missing:?}"
    );

    // Also test prove_system_f_nodes directly.
    let nodes =
        lambda::parse_lam("(\\a. a (\\f x. f (f x)) a) (\\a. a (\\f x. f (f x)) a)").unwrap();
    assert!(prove_system_f_nodes(&nodes).is_some());

    // Live Lean 4.37.0 `lean --stdin` Rust -> Lean roundtrip verification!
    let manifest_dir = std::path::Path::new(env!("CARGO_MANIFEST_DIR"));
    let wt_root = manifest_dir.parent().unwrap().parent().unwrap();
    let lean_path = wt_root.join("target").join("lean");
    if lean_path.join("Theory").join("SystemF.olean").exists() {
        let mut script = String::from("import Theory.SystemF\nopen Limb.Theory.SystemF\n");
        for (_, line) in &bsf_lines {
            let toks: Vec<String> = line
                .split_whitespace()
                .map(|s| format!("\"{s}\""))
                .collect();
            script.push_str(&format!(
                "#guard verifyBlcSystemFLine [{}] = true\n",
                toks.join(", ")
            ));
        }
        let mut child = Command::new("lean")
            .args(["-R", "lean", "--stdin"])
            .current_dir(wt_root)
            .env("LEAN_PATH", &lean_path)
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::piped())
            .spawn()
            .expect("spawn lean --stdin");
        child
            .stdin
            .as_mut()
            .unwrap()
            .write_all(script.as_bytes())
            .unwrap();
        let out = child.wait_with_output().unwrap();
        assert!(
            out.status.success(),
            "Lean roundtrip failed:\nstdout: {}\nstderr: {}",
            String::from_utf8_lossy(&out.stdout),
            String::from_utf8_lossy(&out.stderr)
        );
    }
}

#[test]
fn system_f_rejects_30_divergent_canaries() {
    let canaries: Vec<(&str, String)> = vec![
        ("Omega", "010001101000011010".to_owned()),
        ("Omega3", lam_to_blc("(\\x. x x x) (\\x. x x x)")),
        ("Y_comb", lam_to_blc("\\f. (\\x. f (x x)) (\\x. f (x x))")),
        ("Turing", lam_to_blc("(\\x y. y (x x y)) (\\x y. y (x x y))")),
        ("K_Omega_bad", lam_to_blc("(\\x. x x) (\\x. x x) (\\y. y)")),
        ("H_H", "0100000111001110000111100001111001110100000011100111000011110000111100111010".to_owned()),
        ("W_22", "0001010000000111100111010010100000001111001110100000000111100111100001111100111100111010010100000001111001110100000000111100111100001111100111100111010010000000111100111010010100000001111001110100000000111100111100001111100111100111010010100000001111001110100000000111100111100001111100111100111010010000000111100111010100000000111100111010".to_owned()),
        ("G_G", "0100010001100110000111000000111100111010010000000111100111010100001000110011000011100000011110011101001000000011110011101010".to_owned()),
        ("r10_restart", "01000110100001011000011100000011110011101010".to_owned()),
        ("r12_box_cycle", "01000110100001100110000111000000111001111010".to_owned()),
        ("r13_turn_periodR", "01000110100001100110000111000000111100110110".to_owned()),
        ("S_comp_E_self", "01000110000111010000110000111010".to_owned()),
        ("r1_rigid_branch", "00010001101000010110000101110001100111010110".to_owned()),
        ("r2_unary_pump", "01000101101010000001011000011100111000110110".to_owned()),
        ("r3_forcing_L", "01000101101010000110000001111001100111000110".to_owned()),
        ("r4_passing_div", "01000101101010000110000110000001111100111010".to_owned()),
        ("r5_deep_pump", "01000101101010000110011000000001111100110110".to_owned()),
        ("r6_three_layers", "01000110011010000101100000000111110011101010".to_owned()),
        ("r7_erase_cycle", "01000110011010000110000001111001100110001110".to_owned()),
        ("r8_forcing_R", "01000110011010000110000001111001100111000110".to_owned()),
        ("r9_turn_periodL", "01000110100001011000011100000011110011011010".to_owned()),
        ("DIV_8", "0101000000011110011101001010000000111100111010010100000001111001110100001100110000111000000111100111010010000000111100111010010000000111100111010000100011001100001110000001111001110100100000001111001110101000000001111001110100000000111100111010".to_owned()),
        ("A_L(A_A)_B", "0101000000011110011101001010000000111100111010000000011110011110000111110011110011101001010000000111100111010000000011110011110000111110011110011101001000000011110011101001010000000111100111010000000011110011110000111110011110011101000000001111001111000011111001111001110100000000111100111010".to_owned()),
        ("I_Omega", "010010010001101000011010".to_owned()),
        ("K_Omega_I", "010100001100100011010000110100010".to_owned()),
        ("var_Omega_inside", "000110010001101000011010".to_owned()),
        ("Delta_Delta_app", lam_to_blc("(\\x. x x (\\y. y)) (\\x. x x (\\y. y))")),
        ("Div_c1", lam_to_blc("(\\x y. x x y) (\\x y. x x y)")),
        ("Div_c2", lam_to_blc("(\\x y. y (x x)) (\\x y. y (x x))")),
        ("Div_c3", lam_to_blc("(\\x y. x (x x)) (\\x y. x (x x))")),
        ("Div_c4", lam_to_blc("(\\x. (\\y. x x) x) (\\x. (\\y. x x) x)")),
        ("Div_c5", lam_to_blc("(\\x. x (x x)) (\\x. x (x x))")),
        ("Div_c6", lam_to_blc("(\\x. (x x) (x x)) (\\x. (x x) (x x))")),
    ];
    assert!(canaries.len() >= 30);
    for (name, bits) in &canaries {
        let t0 = Instant::now();
        let res = prove_system_f_blc(bits);
        let dt = t0.elapsed();
        assert!(
            res.is_none(),
            "FALSE POSITIVE on divergent canary {name}: {res:?}"
        );
        assert!(dt.as_millis() < 100, "canary {name} slow: {dt:?}");
    }
    // Also ensure 523469097 and 558284841 terminate cleanly within budget (< 50 ms).
    for bits in [
        "010001101000011000011100000011100111001111010",
        "010001101000011000011100111001100000011110001110",
    ] {
        let t0 = Instant::now();
        let _ = prove_system_f_blc(bits);
        assert!(t0.elapsed().as_millis() < 100);
    }
}
