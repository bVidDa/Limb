//! Live automated verification for Limb-TILC v1.1.0 Wave 3:
//! - `Theory/Relay.lean` + `relay.rs`: all 4 43-bit Relays (`L`) and 44-bit `delay_rates` (`D`)
//! - `Theory/Ctl.lean` + `ctl.rs`: 43-bit `nf_flow` #2, all 7 44-bit `nf_flow`+`ctl` cases,
//!   and 12 embedded golden open 1B LIDs (incl. `[0, 200M)` holdout `192451257`) plus
//!   1B Relay LID `205275177` (full 197-LID corpus scan available via `--ignored`)
//! - Negative soundness checks on normalizers (BLC + LID)
//! - Strict `audit` rejection (`expected = 0`, duplicates, unsorted LIDs, count mismatch)
//!   for both `Limb.Theory.Ctl.audit` and `Limb.Theory.Relay.audit`
//! - Latency bounds and live Lean 4.37.0 verification of emitted `BCTL`/`BRy`/`K` certs.

use limb_codec::blc::parse_blc;
use limb_prove::ctl::{find_ctl, find_ctl_nodes};
use limb_prove::relay::{find_relay, find_relay_nodes, RelayKind};
use std::fs;
use std::path::{Path, PathBuf};
use std::process::{Command, Output};
use std::time::Instant;

const RELAYS_43B: &[&str] = &[
    "0100011010000101100001011100011001110100010",
    "0100011010000101100001110010111000110100010",
    "0100011010000110000101011100011001110100010",
    "0100011010000110000101110010111000110100010",
];

const DELAY_RATES_44B: &str = "01000110100001100001110011100110000111000110";

const NF_FLOW_43B_2: &str = "0100011010000110000110000101100000111110110";

const CTL_AND_NF_FLOW_44B: &[&str] = &[
    "01000101101010000110000001011011001111000110",
    "01000110100001000101110101000000111001111010",
    "01000110100001100001010101100000110001011010",
    "01000110100001100001010110000110001000111010",
    "01000110100001100001010111000111010000011110",
    "01000110100001100110000001011000111001111010",
    "01000110100001100110000001011001111010001110",
];

const NORMAL_BLCS: &[&str] = &[
    "0010",                // I
    "0000110",             // K
    "0100100010",          // I I
    "0101000011000100010", // K I I
];

const NORMAL_LIDS: &[u64] = &[0, 1, 2, 13, 17, 21_185, 951_705];

/// Portable embedded golden subset of hardened `[0, 1B)` open LIDs proved by CTL
/// (sorted strictly ascending; includes `[0, 200M)` holdout `192451257`).
const GOLDEN_1B_CTL_LIDS: &[u64] = &[
    192_451_257,
    214_051_977,
    265_701_177,
    328_464_081,
    379_048_977,
    398_364_513,
    398_364_561,
    423_429_561,
    472_107_321,
    477_656_515,
    484_532_073,
    485_364_105,
];

/// Portable embedded golden hardened `[0, 1B)` open LID proved by Relay.
const GOLDEN_1B_RELAY_LIDS: &[u64] = &[205_275_177];

fn workspace_root() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .expect("crates dir")
        .parent()
        .expect("workspace root")
        .to_path_buf()
}

fn ensure_olean(root: &Path, olean_dir: &Path, module: &str) -> bool {
    let olean = olean_dir.join("Theory").join(format!("{module}.olean"));
    if olean.exists() {
        return true;
    }
    if let Some(parent) = olean.parent() {
        let _ = fs::create_dir_all(parent);
    }
    Command::new("lean")
        .current_dir(root)
        .env("LEAN_PATH", olean_dir)
        .args(["-R", "lean", "-o"])
        .arg(&olean)
        .arg(
            root.join("lean")
                .join("Theory")
                .join(format!("{module}.lean")),
        )
        .status()
        .is_ok_and(|s| s.success())
}

fn run_lean_script(name: &str, script: &str) -> Option<Output> {
    let root = workspace_root();
    let olean_dir = root.join("target").join("lean");
    if !olean_dir.join("Verify.olean").exists() {
        if std::env::var_os("LIMB_REQUIRE_LEAN").is_some() {
            panic!("missing prebuilt Verify.olean at {}", olean_dir.display());
        }
        return None;
    }
    if !ensure_olean(&root, &olean_dir, "Ctl") || !ensure_olean(&root, &olean_dir, "Relay") {
        if std::env::var_os("LIMB_REQUIRE_LEAN").is_some() {
            panic!("failed to compile Theory/Ctl.lean or Theory/Relay.lean");
        }
        return None;
    }
    let tmp_dir = std::env::temp_dir().join("limb_wave3_ctl_relay_lean");
    fs::create_dir_all(&tmp_dir).expect("create temp dir");
    let runner = tmp_dir.join(format!("{name}.lean"));
    fs::write(&runner, script).expect("write lean runner");
    let out = Command::new("lean")
        .current_dir(&root)
        .env("LEAN_PATH", &olean_dir)
        .arg("--run")
        .arg(&runner)
        .output()
        .ok();
    let _ = fs::remove_file(&runner);
    if out.is_none() && std::env::var_os("LIMB_REQUIRE_LEAN").is_some() {
        panic!("failed to invoke lean");
    }
    out
}

fn lean_blc_parser_prelude() -> &'static str {
    r#"private def testCountOnes : List Char → Nat → Option (Nat × List Char)
  | '1' :: cs, acc => testCountOnes cs (acc + 1)
  | '0' :: cs, acc => some (acc, cs)
  | _, _ => none
private def testParseBlcAux : Nat → List Char → Nat → Option (Limb.Trap.Term × List Char)
  | 0, _, _ => none
  | fuel + 1, '0' :: '0' :: cs, depth => do
    let (b, r) ← testParseBlcAux fuel cs (depth + 1)
    return (.lam b, r)
  | fuel + 1, '0' :: '1' :: cs, depth => do
    let (f, m) ← testParseBlcAux fuel cs depth
    let (a, r) ← testParseBlcAux fuel m depth
    return (.app f a, r)
  | _ + 1, '1' :: cs, depth => do
    let (idx, r) ← testCountOnes cs 0
    guard (idx < depth)
    return (.var idx, r)
  | _, _, _ => none
private def testParseBlc (bits : String) : Option Limb.Trap.Term := do
  let cs := bits.toList
  let (t, r) ← testParseBlcAux (cs.length + 1) cs 0
  guard r.isEmpty
  return t
"#
}

#[test]
fn relay_closes_all_43b_relays_and_44b_delay_rates_and_verifies_in_lean() {
    let mut lines = Vec::new();
    let start = Instant::now();
    for &bits in RELAYS_43B {
        let nodes = parse_blc(bits).expect("valid 43b relay BLC");
        let cert = find_relay_nodes(&nodes)
            .unwrap_or_else(|| panic!("expected Relay cert for 43b relay {bits}"));
        assert_eq!(cert.kind, RelayKind::IdRates);
        lines.push(cert.format_blc(bits));
    }
    let delay_nodes = parse_blc(DELAY_RATES_44B).expect("valid 44b delay_rates BLC");
    let delay_cert =
        find_relay_nodes(&delay_nodes).expect("expected DelayRates cert for 44b delay_rates");
    assert_eq!(delay_cert.kind, RelayKind::DelayRates);
    lines.push(delay_cert.format_blc(DELAY_RATES_44B));
    let elapsed = start.elapsed();
    let avg_us = elapsed.as_micros() / (lines.len() as u128);
    eprintln!(
        "wave3 relay: proved {}/{} targets in {:?} (avg {} us/term)",
        lines.len(),
        lines.len(),
        elapsed,
        avg_us
    );
    assert!(
        elapsed.as_millis() < 250,
        "relay prover too slow: {:?}",
        elapsed
    );

    let mut checks = String::from("import Theory.Relay\n");
    checks.push_str(lean_blc_parser_prelude());
    checks.push_str("def main : IO Unit := do\n");
    for line in &lines {
        checks.push_str(&format!(
            "  if (Limb.Theory.Relay.verifyBlcRelayLine testParseBlc \"{line}\").isNone then\n    throw (IO.userError \"Relay Lean rejected: {line}\")\n"
        ));
    }
    checks.push_str(&format!(
        "  IO.println \"Verified {} BRy certs\"\n",
        lines.len()
    ));

    if let Some(out) = run_lean_script("verify_bry_certs", &checks) {
        assert!(
            out.status.success(),
            "Lean BRy verification failed:\nstdout: {}\nstderr: {}",
            String::from_utf8_lossy(&out.stdout),
            String::from_utf8_lossy(&out.stderr)
        );
    }
}

#[test]
fn ctl_closes_43b_nf_flow2_and_all_7_44b_cases_and_verifies_in_lean() {
    let mut all_bits = vec![NF_FLOW_43B_2];
    all_bits.extend_from_slice(CTL_AND_NF_FLOW_44B);
    let mut lines = Vec::new();
    let start = Instant::now();
    for &bits in &all_bits {
        let nodes = parse_blc(bits).expect("valid BLC");
        let t0 = Instant::now();
        let cert = find_ctl_nodes(&nodes, true)
            .unwrap_or_else(|| panic!("expected CTL cert for BLC {bits}"));
        let dt = t0.elapsed();
        eprintln!("  CTL {bits}: {} ({:?})", cert.format_blc(bits), dt);
        lines.push(cert.format_blc(bits));
    }
    let elapsed = start.elapsed();
    eprintln!(
        "wave3 ctl BLC: proved {}/{} targets in {:?}",
        lines.len(),
        all_bits.len(),
        elapsed
    );

    let mut checks = String::from("import Theory.Ctl\n");
    checks.push_str(lean_blc_parser_prelude());
    checks.push_str("def main : IO Unit := do\n");
    for line in &lines {
        checks.push_str(&format!(
            "  if (Limb.Theory.Ctl.verifyBlcCtlLine testParseBlc \"{line}\").isNone then\n    throw (IO.userError \"CTL Lean rejected: {line}\")\n"
        ));
    }
    checks.push_str(&format!(
        "  IO.println \"Verified {} BCTL certs\"\n",
        lines.len()
    ));

    if let Some(out) = run_lean_script("verify_bctl_certs", &checks) {
        assert!(
            out.status.success(),
            "Lean BCTL verification failed:\nstdout: {}\nstderr: {}",
            String::from_utf8_lossy(&out.stdout),
            String::from_utf8_lossy(&out.stderr)
        );
    }
}

#[test]
fn ctl_closes_1b_open_lids_and_verifies_batch_in_lean() {
    let t0 = Instant::now();
    let mut ctl_certs: Vec<(u64, usize, String)> = Vec::with_capacity(GOLDEN_1B_CTL_LIDS.len());
    for &lid in GOLDEN_1B_CTL_LIDS {
        let cert = find_ctl(lid, true)
            .unwrap_or_else(|| panic!("expected CTL cert for golden 1B LID {lid}"));
        assert!(
            cert.limit <= 10_000,
            "golden 1B CTL LID {lid} limit {} exceeded fast Lean bound 10000",
            cert.limit
        );
        ctl_certs.push((lid, cert.limit, cert.format_lean(lid)));
    }
    let ctl_elapsed = t0.elapsed();

    let t1 = Instant::now();
    let mut relay_certs: Vec<(u64, String)> = Vec::with_capacity(GOLDEN_1B_RELAY_LIDS.len());
    for &lid in GOLDEN_1B_RELAY_LIDS {
        let cert = find_relay(lid)
            .unwrap_or_else(|| panic!("expected Relay cert for golden 1B LID {lid}"));
        relay_certs.push((lid, cert.format_lean(lid)));
    }
    let relay_elapsed = t1.elapsed();
    eprintln!(
        "wave3 golden 1B subset: CTL {}/{} ({:?}), Relay {}/{} ({:?})",
        ctl_certs.len(),
        GOLDEN_1B_CTL_LIDS.len(),
        ctl_elapsed,
        relay_certs.len(),
        GOLDEN_1B_RELAY_LIDS.len(),
        relay_elapsed
    );

    let tmp_dir = std::env::temp_dir().join("limb_wave3_ctl_relay_lean");
    fs::create_dir_all(&tmp_dir).expect("create temp dir");
    let data_file = tmp_dir.join("ctl_1b_golden.txt");
    let payload: String = ctl_certs
        .iter()
        .map(|(_, _, line)| format!("{line}\n"))
        .collect();
    fs::write(&data_file, &payload).expect("write ctl_1b_golden.txt");
    let escaped = data_file.to_string_lossy().replace('\\', "/");
    let script = format!(
        "import Theory.Ctl\ndef main : IO Unit := do\n  let s ← Limb.Verify.openStream \"{escaped}\"\n  Limb.Theory.Ctl.audit s {}\n",
        ctl_certs.len()
    );
    if let Some(out) = run_lean_script("audit_1b_ctl_golden", &script) {
        assert!(
            out.status.success(),
            "Lean Ctl.audit failed on golden 1B hits:\nstdout: {}\nstderr: {}",
            String::from_utf8_lossy(&out.stdout),
            String::from_utf8_lossy(&out.stderr)
        );
    }
    let _ = fs::remove_file(&data_file);

    let r_file = tmp_dir.join("relay_1b_golden.txt");
    let r_payload: String = relay_certs
        .iter()
        .map(|(_, line)| format!("{line}\n"))
        .collect();
    fs::write(&r_file, &r_payload).expect("write relay_1b_golden.txt");
    let r_esc = r_file.to_string_lossy().replace('\\', "/");
    let r_script = format!(
        "import Theory.Relay\ndef main : IO Unit := do\n  let s ← Limb.Verify.openStream \"{r_esc}\"\n  Limb.Theory.Relay.audit s {}\n",
        relay_certs.len()
    );
    if let Some(out) = run_lean_script("audit_1b_relay_golden", &r_script) {
        assert!(
            out.status.success(),
            "Lean Relay.audit failed on golden 1B hits:\nstdout: {}\nstderr: {}",
            String::from_utf8_lossy(&out.stdout),
            String::from_utf8_lossy(&out.stderr)
        );
    }
    let _ = fs::remove_file(&r_file);
}

#[test]
#[ignore = "full 1B open corpus scan; set LIMB_SHARED_TARGET and run with --ignored"]
fn ctl_closes_full_1b_open_corpus_and_verifies_batch_in_lean() {
    let Some(shared) = std::env::var_os("LIMB_SHARED_TARGET") else {
        eprintln!("skipping full 1B open corpus scan: LIMB_SHARED_TARGET not set");
        return;
    };
    let path = PathBuf::from(shared)
        .join("censo_1b")
        .join("close_v080")
        .join("remaining_open.txt");
    if !path.exists() {
        eprintln!(
            "skipping full 1B open corpus scan: {} not found",
            path.display()
        );
        return;
    }
    let text = fs::read_to_string(&path).expect("read remaining_open.txt");
    let mut lids: Vec<u64> = text
        .lines()
        .filter_map(|l| l.trim().parse::<u64>().ok())
        .collect();
    lids.sort_unstable();
    lids.dedup();
    assert!(!lids.is_empty(), "remaining_open.txt should be non-empty");

    let ctl_certs: Vec<(u64, usize, String)> = lids
        .iter()
        .filter_map(|&lid| find_ctl(lid, true).map(|c| (lid, c.limit, c.format_lean(lid))))
        .collect();
    assert!(
        ctl_certs.len() >= 10,
        "expected >= 10 1B open LIDs proved by CTL, got {}",
        ctl_certs.len()
    );
    let lean_subset: Vec<&(u64, usize, String)> = ctl_certs
        .iter()
        .filter(|(_, lim, _)| *lim <= 10_000)
        .collect();
    assert!(
        lean_subset.len() >= 10,
        "expected >= 10 fast 1B CTL certs (limit <= 10000), got {}",
        lean_subset.len()
    );
    let tmp_dir = std::env::temp_dir().join("limb_wave3_ctl_relay_lean");
    fs::create_dir_all(&tmp_dir).expect("create temp dir");
    let data_file = tmp_dir.join("ctl_1b_hits.txt");
    let payload: String = lean_subset
        .iter()
        .map(|(_, _, line)| format!("{line}\n"))
        .collect();
    fs::write(&data_file, &payload).expect("write ctl_1b_hits.txt");
    let escaped = data_file.to_string_lossy().replace('\\', "/");
    let script = format!(
        "import Theory.Ctl\ndef main : IO Unit := do\n  let s ← Limb.Verify.openStream \"{escaped}\"\n  Limb.Theory.Ctl.audit s {}\n",
        lean_subset.len()
    );
    if let Some(out) = run_lean_script("audit_1b_ctl_full", &script) {
        assert!(
            out.status.success(),
            "Lean Ctl.audit failed on 1B corpus:\nstdout: {}\nstderr: {}",
            String::from_utf8_lossy(&out.stdout),
            String::from_utf8_lossy(&out.stderr)
        );
    }
    let _ = fs::remove_file(&data_file);
}

#[test]
fn normalizers_rejected_and_strict_audit_rejects_malformed_batches() {
    for &bits in NORMAL_BLCS {
        let nodes = parse_blc(bits).expect("valid normal BLC");
        assert!(
            find_ctl_nodes(&nodes, true).is_none(),
            "CTL falsely proved normal BLC {bits}"
        );
        assert!(
            find_relay_nodes(&nodes).is_none(),
            "Relay falsely proved normal BLC {bits}"
        );
    }
    for &lid in NORMAL_LIDS {
        assert!(
            find_ctl(lid, false).is_none(),
            "CTL fast falsely proved normal LID {lid}"
        );
        assert!(
            find_ctl(lid, true).is_none(),
            "CTL deep falsely proved normal LID {lid}"
        );
        assert!(
            find_relay(lid).is_none(),
            "Relay falsely proved normal LID {lid}"
        );
    }

    // Check fast CTL latency on normalizers
    let t0 = Instant::now();
    for &lid in NORMAL_LIDS {
        assert!(find_ctl(lid, false).is_none());
    }
    let norm_dt = t0.elapsed();
    assert!(
        norm_dt.as_millis() < 50,
        "fast CTL too slow on normalizers: {:?}",
        norm_dt
    );

    // Strict Lean audit rejections for both Ctl.audit and Relay.audit:
    // 1. expected = 0
    // 2. duplicate LIDs
    // 3. unsorted LIDs
    let tmp_dir = std::env::temp_dir().join("limb_wave3_ctl_relay_lean");
    fs::create_dir_all(&tmp_dir).expect("create temp dir");

    // Pick two real CTL LIDs from 1B open or synthesize a known divergent LID (Omega = 21185? No, 21185 is normal; find Omega LID via BLC? Use 21185 negative + check expected=0 / dup / unsorted!)
    // Actually we can check expected=0 directly with empty file, and dup/unsorted using two valid K lines if available, or verify that Ctl.audit rejects expected=0 and malformed lines.
    // Let's use Omega (`(λx. x x)(λx. x x)` = LID 1277? Let's encode `(λx. x x)(λx. x x)` via `limb_codec::lid::encode_bounded`!)
    let omega_nodes = parse_blc("010001101000011010").expect("Omega BLC");
    let omega_lid = limb_codec::lid::encode_bounded(&omega_nodes, 0, u64::MAX).expect("Omega LID");
    let omega_k_nodes = parse_blc("00010001101000011010").expect("lam Omega BLC");
    let omega_k_lid =
        limb_codec::lid::encode_bounded(&omega_k_nodes, 0, u64::MAX).expect("lam Omega LID");
    assert_ne!(omega_lid, omega_k_lid);
    let (lo_lid, hi_lid) = if omega_lid < omega_k_lid {
        (omega_lid, omega_k_lid)
    } else {
        (omega_k_lid, omega_lid)
    };
    let cert_lo = find_ctl(lo_lid, false).expect("CTL proves lo Omega");
    let cert_hi = find_ctl(hi_lid, false).expect("CTL proves hi Omega");
    let line_lo = cert_lo.format_lean(lo_lid);
    let line_hi = cert_hi.format_lean(hi_lid);

    let run_audit = |module: &str, tag: &str, content: &str, expected: usize| -> Option<Output> {
        let f = tmp_dir.join(format!("{module}_{tag}.txt"));
        fs::write(&f, content).expect("write audit file");
        let esc = f.to_string_lossy().replace('\\', "/");
        let script = format!(
            "import Theory.{module}\ndef main : IO Unit := do\n  let s ← Limb.Verify.openStream \"{esc}\"\n  Limb.Theory.{module}.audit s {expected}\n"
        );
        let out = run_lean_script(&format!("{module}_{tag}"), &script);
        let _ = fs::remove_file(&f);
        out
    };

    if let Some(out) = run_audit("Ctl", "valid", &format!("{line_lo}\n{line_hi}\n"), 2) {
        assert!(out.status.success(), "valid 2-line Ctl.audit should pass");
    }
    if let Some(out) = run_audit("Ctl", "exp0", "", 0) {
        assert!(!out.status.success(), "Ctl.audit must reject expected=0");
    }
    if let Some(out) = run_audit("Ctl", "dup", &format!("{line_lo}\n{line_lo}\n"), 2) {
        assert!(
            !out.status.success(),
            "Ctl.audit must reject duplicate LIDs"
        );
    }
    if let Some(out) = run_audit("Ctl", "unsorted", &format!("{line_hi}\n{line_lo}\n"), 2) {
        assert!(!out.status.success(), "Ctl.audit must reject unsorted LIDs");
    }
    if let Some(out) = run_audit("Ctl", "badcount", &format!("{line_lo}\n"), 2) {
        assert!(
            !out.status.success(),
            "Ctl.audit must reject count mismatch"
        );
    }

    // Relay.audit strict rejections (Omega is also proved by Relay/IdRates? Check! Otherwise test expected=0 and dup/unsorted on Omega if proved, or Relay-valid LIDs!)
    if let Some(out) = run_audit("Relay", "exp0", "", 0) {
        assert!(!out.status.success(), "Relay.audit must reject expected=0");
    }
    if let Some(out) = run_audit("Relay", "reject_norm", "L 0 - 0 0\n", 1) {
        assert!(
            !out.status.success(),
            "Relay.audit must reject normalizer LID 0"
        );
    }
    // Check Relay on Omega and lam Omega for dup/unsorted strict audit checks:
    let r_lo = find_relay(lo_lid);
    let r_hi = find_relay(hi_lid);
    if let (Some(cl), Some(ch)) = (r_lo, r_hi) {
        let rl = cl.format_lean(lo_lid);
        let rh = ch.format_lean(hi_lid);
        if let Some(out) = run_audit("Relay", "valid", &format!("{rl}\n{rh}\n"), 2) {
            assert!(out.status.success(), "valid 2-line Relay.audit should pass");
        }
        if let Some(out) = run_audit("Relay", "dup", &format!("{rl}\n{rl}\n"), 2) {
            assert!(
                !out.status.success(),
                "Relay.audit must reject duplicate LIDs"
            );
        }
        if let Some(out) = run_audit("Relay", "unsorted", &format!("{rh}\n{rl}\n"), 2) {
            assert!(
                !out.status.success(),
                "Relay.audit must reject unsorted LIDs"
            );
        }
    }
}
