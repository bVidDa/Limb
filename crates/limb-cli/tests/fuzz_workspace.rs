//! Deterministic seeded workspace fuzzing for `limb-index::golf` (pure-β soundness,
//! zero η-reductions, live `Links.lean` batch verification) and `limb-ait` invariants.

use limb_ait::{
    a114852, blc_width, certify_omega, enumerate_closed, solomonoff_distribution, CensusConfig,
};
use limb_codec::lambda::{format_lam, parse_lam};
use limb_codec::{edges, lid, Limits, Node, Rank, Status};
use limb_eval::Engine;
use limb_index::golf::{golf_tree, GolfConfig, Metric};
use limb_prove::meet;
use num_bigint::BigUint;
use std::collections::HashSet;
use std::io::Write;
use std::path::PathBuf;
use std::process::{Command, Output, Stdio};

struct SplitMix64(u64);

impl SplitMix64 {
    fn next_u64(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9E37_79B9_7F4A_7C15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
        z ^ (z >> 31)
    }
    fn range(&mut self, bound: u64) -> u64 {
        self.next_u64() % bound
    }
}

fn gen_closed(rng: &mut SplitMix64, apps: usize, max_lam: u64) -> Vec<Node> {
    fn build(rng: &mut SplitMix64, depth: u64, apps: usize, max_lam: u64, out: &mut Vec<Node>) {
        let k = u64::from(depth == 0).max(rng.range(max_lam + 1));
        let (d, idx) = (depth + k, out.len());
        if apps == 0 {
            out.push(Node::var(k, rng.range(d)));
        } else {
            out.push(Node::app(k, 0));
            let left = rng.range(apps as u64) as usize;
            build(rng, d, left, max_lam, out);
            out[idx].right = out.len();
            build(rng, d, apps - 1 - left, max_lam, out);
        }
    }
    let mut out = Vec::with_capacity(2 * apps + 1);
    build(rng, 0, apps, max_lam, &mut out);
    out
}

/// Generate a closed β-normal form (neutral head under outer λs, zero β-redexes).
fn gen_closed_normal(rng: &mut SplitMix64, apps: usize) -> Vec<Node> {
    fn build(rng: &mut SplitMix64, depth: u64, apps: usize, neutral: bool, out: &mut Vec<Node>) {
        let k = if neutral { 0 } else { rng.range(3) };
        let (d, idx) = (depth + k, out.len());
        if apps == 0 {
            out.push(Node::var(k, rng.range(d)));
        } else {
            out.push(Node::app(k, 0));
            let left = rng.range(apps as u64) as usize;
            build(rng, d, left, true, out);
            out[idx].right = out.len();
            build(rng, d, apps - 1 - left, false, out);
        }
    }
    let mut out = Vec::with_capacity(2 * apps + 1);
    let outer = 1 + rng.range(3);
    if apps == 0 {
        out.push(Node::var(outer, rng.range(outer)));
    } else {
        out.push(Node::app(outer, 0));
        let left = rng.range(apps as u64) as usize;
        build(rng, outer, left, true, &mut out);
        out[0].right = out.len();
        build(rng, outer, apps - 1 - left, false, &mut out);
    }
    assert!(edges::first_redex(&out).is_none());
    out
}

fn limb_verify_exe() -> Option<PathBuf> {
    let root = PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .unwrap()
        .parent()
        .unwrap()
        .to_path_buf();
    let exe = root.join("target").join("lean").join(if cfg!(windows) {
        "limb_verify.exe"
    } else {
        "limb_verify"
    });
    if exe.exists() {
        return Some(exe);
    }
    if std::env::var_os("LIMB_REQUIRE_LEAN").is_some() {
        panic!(
            "missing Lean verifier at {} — build it first with `scripts/verify_lean.ps1`",
            exe.display()
        );
    }
    None
}

fn run_lean_links(exe: &PathBuf, payload: &str, count: usize, limit: &BigUint) -> Output {
    let mut child = Command::new(exe)
        .args(["links", "-", &count.to_string(), &limit.to_string()])
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .expect("spawn limb_verify links");
    child
        .stdin
        .take()
        .unwrap()
        .write_all(payload.as_bytes())
        .unwrap();
    child.wait_with_output().expect("wait limb_verify links")
}

fn verify_link_in_rust(engine: &mut Engine, line: &str, max_id: &mut BigUint) {
    let parts: Vec<&str> = line.split_whitespace().collect();
    assert_eq!(parts.len(), 4, "bad link: {line}");
    let lhs = BigUint::parse_bytes(parts[0].as_bytes(), 10).expect("lhs");
    let rhs = BigUint::parse_bytes(parts[1].as_bytes(), 10).expect("rhs");
    assert_ne!(lhs, rhs, "self-link: {line}");
    if lhs > *max_id {
        *max_id = lhs.clone();
    }
    if rhs > *max_id {
        *max_id = rhs.clone();
    }
    let replay = |eng: &mut Engine, rank: &Rank, paths: &str| -> Rank {
        if let Rank::Small(n) = *rank {
            return meet::follow(eng, n, paths).unwrap_or_else(|| panic!("follow failed: {line}"));
        }
        let mut cur = rank.clone();
        if paths != "-" {
            for p in paths.split(',') {
                cur = eng
                    .at(&cur, 0, if p == "r" { "" } else { p })
                    .expect("overflow")
                    .unwrap_or_else(|| panic!("bad path {p} in {line}"));
            }
        }
        cur
    };
    assert_eq!(
        replay(engine, &Rank::from(lhs), parts[2]),
        replay(engine, &Rank::from(rhs), parts[3]),
        "endpoints did not meet: {line}"
    );
}

#[test]
fn fuzz_golf_pure_beta_soundness_zero_eta_and_lean_links() {
    let mut rng = SplitMix64(0x51A7_C0DE_1000_0001);
    let mut engine = Engine::default();
    let limits = Limits {
        context: 0,
        steps: 512,
        nodes: 4096,
    };
    let (mut links, mut max_id) = (Vec::new(), BigUint::from(0u8));
    let (mut nf_in, mut nf_out) = (Vec::new(), Vec::new());

    // 1. Random normalizable terms across Metric::{Blc, Lid, Nodes} and au=false/true.
    let mut checked_normal = 0usize;
    for i in 0..72usize {
        let apps = 1 + (rng.range(9) as usize);
        let tree = gen_closed(&mut rng, apps, 3);
        let Some((Status::Normal, _)) = engine.normalize_tree(&tree, limits, &mut nf_in) else {
            continue;
        };
        checked_normal += 1;
        let cfg = GolfConfig {
            metric: [Metric::Blc, Metric::Lid, Metric::Nodes][i % 3],
            enable_au: i % 2 == 1,
            bfs_states: 64,
            bfs_depth: 4,
            extract_work: 30_000,
            synth_stop: 512,
            ..GolfConfig::default()
        };
        let res = golf_tree(&tree, &cfg).expect("golf_tree");
        assert!(
            res.metric_after <= res.metric_before,
            "metric regressed #{i}"
        );
        let (st, _) = engine
            .normalize_tree(&res.best_tree, limits, &mut nf_out)
            .unwrap();
        assert_eq!((st, &nf_out), (Status::Normal, &nf_in), "β-NF drift #{i}");
        if let Some(cert) = res.link {
            verify_link_in_rust(&mut engine, &cert, &mut max_id);
            links.push(cert);
        }
    }
    assert!(checked_normal >= 45 && links.len() >= 15);

    // 2. 60 systematic η-redex terms `\f x. f M x` (strict η-reduct `\f. f M`): ZERO η-reductions.
    let mut seen_eta = HashSet::new();
    let (mut eta_n, mut tries) = (0usize, 0usize);
    while eta_n < 60 && tries < 300 {
        tries += 1;
        let m_apps = rng.range(5) as usize;
        let m_lam = format_lam(&gen_closed_normal(&mut rng, m_apps));
        if !seen_eta.insert(m_lam.clone()) {
            continue;
        }
        let eta_term = parse_lam(&format!("\\f x. f ({m_lam}) x")).expect("eta term");
        let eta_reduct = parse_lam(&format!("\\f. f ({m_lam})")).expect("eta reduct");
        assert_ne!(eta_term, eta_reduct);
        let cfg = GolfConfig {
            metric: [Metric::Blc, Metric::Lid, Metric::Nodes][eta_n % 3],
            enable_au: true,
            bfs_states: 64,
            bfs_depth: 4,
            extract_work: 20_000,
            synth_stop: 1024,
            ..GolfConfig::default()
        };
        let res = golf_tree(&eta_term, &cfg).expect("golf eta");
        assert_ne!(
            res.best_tree, eta_reduct,
            "η-reduction on \\f x. f ({m_lam}) x"
        );
        let (st, _) = engine
            .normalize_tree(&res.best_tree, limits, &mut nf_out)
            .unwrap();
        assert_eq!(
            (st, &nf_out),
            (Status::Normal, &eta_term),
            "β-NF drift on η #{eta_n}"
        );
        if let Some(cert) = res.link {
            verify_link_in_rust(&mut engine, &cert, &mut max_id);
            links.push(cert);
        }
        eta_n += 1;
    }
    assert_eq!(eta_n, 60);

    // 3. Single batched Lean `links` audit + rejection of mutated links (when limb_verify is built).
    let Some(exe) = limb_verify_exe() else {
        eprintln!("skipping live Lean links audit: limb_verify not built");
        return;
    };
    let payload: String = links.iter().map(|l| format!("{l}\n")).collect();
    let out = run_lean_links(&exe, &payload, links.len(), &(max_id + 1u8));
    assert!(
        out.status.success(),
        "Lean links rejected ({}): {}",
        links.len(),
        String::from_utf8_lossy(&out.stderr)
    );
    let lim = BigUint::from(100u64);
    for (tag, bad) in [
        ("non-beta", "1 0 - -\n"),
        ("self-link", "13 13 - -\n"),
        ("bad-path", "13 0 1 -\n"),
        ("bad-target", "13 1 r,r -\n"),
        ("eta-fake", "15 0 - -\n"),
    ] {
        assert!(
            !run_lean_links(&exe, bad, 1, &lim).status.success(),
            "accepted bad {tag}"
        );
    }
}

#[test]
fn fuzz_ait_a114852_omega_monotonicity_and_solomonoff_conservation() {
    let (mut total_enum, mut expected_sum) = (0u128, 0u128);
    for n in 4..=24usize {
        let mut count = 0u128;
        enumerate_closed(n, &mut |tree, has_redex| {
            count += 1;
            assert_eq!(blc_width(tree), n as u64);
            assert_eq!(has_redex, edges::first_redex(tree).is_some());
            if n <= 16 {
                let mut dec = Vec::new();
                lid::encode(tree, 0).unwrap().decode(0, &mut dec).unwrap();
                assert_eq!(dec.as_slice(), tree);
            }
        });
        let exp = a114852(n);
        assert_eq!(count, exp, "A114852 mismatch at {n}");
        total_enum += count;
        expected_sum += exp;
    }
    assert_eq!(total_enum, expected_sum);
    assert!(total_enum > 10_000);

    let cfg = CensusConfig::default();
    let (o16, o20, o24) = (
        certify_omega(16, cfg),
        certify_omega(20, cfg),
        certify_omega(24, cfg),
    );
    assert_eq!(
        (o16.census_open, o20.census_open, o24.census_open),
        (0, 0, 0)
    );
    assert!(o16.lower_q128 <= o20.lower_q128 && o20.lower_q128 <= o24.lower_q128);
    assert!(o24.lower_q128 < o24.upper_q128);
    assert!(o24.upper_q128 <= o20.upper_q128 && o20.upper_q128 <= o16.upper_q128);

    let sol = solomonoff_distribution(20, 0, cfg);
    assert!(!sol.entries.is_empty());
    let sum_prior: u128 = sol.entries.iter().map(|e| e.prior_q128).sum();
    assert_eq!(sum_prior, sol.total_mass_q128);
    assert!(sum_prior <= o20.lower_q128);
    for e in &sol.entries {
        assert!(e.speed_prior_lo_q128 <= e.speed_prior_hi_q128);
        assert!(e.speed_prior_hi_q128 <= e.prior_q128);
        assert!(e.k_bits <= 20);
    }
}
