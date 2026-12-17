//! Deterministic seeded differential fuzzing for `limb-codec`, `limb-eval`, `limb-prove`,
//! and live Lean 4.37.0 `BlcVerify.lean` (`BN`, `B`, `BH`, `BR`, `BP`, `BA`, `BS`).

use limb_codec::{
    blc,
    boxchar::{render, render_with_limit, Charset, DiagramStyle},
    lambda::{blc_bit_len, format_db, format_lam, parse_lam},
    lid, Limits, Node, Rank, Status, APP,
};
use limb_eval::{grammar::Budget, Engine};
use limb_prove::{
    extended_tables::extended_tables,
    patterns::{find_pattern, find_pattern_nodes},
    rates::{find_rate, find_rate_nodes},
    routes::{RouteArena, RouteMode, RouteOutcome},
    schemes::find_scheme_nodes,
    synth_safe::synth_safe_nodes,
    tables::{self, format_lean_table},
    trap::ProofKind,
    tree::{prove_tree, TableCatalog, TreeCert, TreeProof, TreeProveOpts},
    unitaries::find_unitary_nodes,
};
use num_bigint::BigUint;
use std::{
    collections::{BTreeMap, HashSet},
    io::Write,
    path::PathBuf,
    process::{Command, Output, Stdio},
};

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

fn gen_tree(rng: &mut SplitMix64, ctx: u64, apps: usize, max_lam: u64) -> Vec<Node> {
    fn build(rng: &mut SplitMix64, depth: u64, apps: usize, max_lam: u64, out: &mut Vec<Node>) {
        let extra = if rng.range(5) == 0 {
            1 + rng.range(max_lam)
        } else {
            rng.range(3.min(max_lam + 1))
        };
        let k = u64::from(depth == 0).max(if max_lam == 0 { 0 } else { extra });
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
    build(rng, ctx, apps, max_lam, &mut out);
    out
}

fn tree_to_unitary_tape(tree: &[Node], ctx: u64) -> Vec<u64> {
    let (mut out, mut stack, mut depth) = (Vec::new(), Vec::new(), ctx);
    for &n in tree {
        out.extend(std::iter::repeat_n(0, n.k as usize));
        depth += n.k;
        if n.v == APP {
            out.push(1);
            stack.push(depth);
        } else {
            out.push((depth - 1 - n.v) + 2);
            depth = stack.pop().unwrap_or(depth);
        }
    }
    out
}

fn run_lean_blc(payload: &str, expected: Option<usize>) -> Option<Output> {
    let exe = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join(if cfg!(windows) {
        "../../target/lean/limb_verify.exe"
    } else {
        "../../target/lean/limb_verify"
    });
    if !exe.exists() {
        if std::env::var_os("LIMB_REQUIRE_LEAN").is_some() {
            panic!("missing Lean verifier at {}", exe.display());
        }
        return None;
    }
    let mut cmd = Command::new(exe);
    cmd.args(["blc", "-"]);
    if let Some(n) = expected {
        cmd.arg(n.to_string());
    }
    let mut c = cmd
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .unwrap();
    c.stdin
        .take()
        .unwrap()
        .write_all(payload.as_bytes())
        .unwrap();
    Some(c.wait_with_output().unwrap())
}

#[test]
fn fuzz_codec_formatters_and_boxchar_invariants() {
    let mut rng = SplitMix64(0x51A7_C0DE_0000_0001);
    let (mut big_hits, mut wide60, mut wide200) = (0usize, 0usize, 0usize);
    let mut closed = Vec::with_capacity(400);

    // 320 random closed (2..80 nodes), 40 long binder runs (k=1..40), 20 deep chains, 20 wide (>60b/>200b).
    for i in 0..320 {
        let apps = 1 + (rng.range(39) as usize);
        let ml = if i % 10 == 0 { 12 } else { 4 };
        closed.push(gen_tree(&mut rng, 0, apps, ml));
    }
    for k in 1..=40u64 {
        let mut t = gen_tree(&mut rng, k, 1 + (k as usize % 6), 2);
        t[0].k += k;
        closed.push(t);
    }
    for d in 1..=20usize {
        let step = if d % 2 == 0 { "(a " } else { "b (" };
        let s = format!("\\a b. {}a{}", step.repeat(d), ")".repeat(d));
        closed.push(parse_lam(&s).unwrap());
    }
    for w in 0..20usize {
        let lams = if w < 10 { 26 + w } else { 95 + w };
        let body = [r"(\x. x) (\y. y)", r"(\x. x x) (\x. x x)"][w % 2];
        closed.push(parse_lam(&format!("{}{body}", r"\a. ".repeat(lams))).unwrap());
    }

    let mut decoded = Vec::new();
    for (idx, tree) in closed.iter().enumerate() {
        assert_eq!(parse_lam(&format_lam(tree)).unwrap(), *tree, "lam #{idx}");
        assert_eq!(parse_lam(&format_db(tree)).unwrap(), *tree, "db #{idx}");
        let blc_s = blc::format_blc(tree).unwrap();
        assert_eq!(blc_bit_len(tree), blc_s.len(), "blc_bit_len #{idx}");
        assert_eq!(blc::parse_blc(&blc_s).unwrap(), *tree, "blc #{idx}");
        wide60 += usize::from(blc_s.len() > 60);
        wide200 += usize::from(blc_s.len() > 200);

        let rank = lid::encode(tree, 0).unwrap();
        big_hits += usize::from(matches!(rank, Rank::Big(_)));
        rank.decode(0, &mut decoded).unwrap();
        assert_eq!(decoded, *tree, "lid #{idx}");

        if !(80..360).contains(&idx) {
            for (s, c) in [
                (DiagramStyle::Standard, Charset::Unicode),
                (DiagramStyle::Alt, Charset::Ascii),
            ] {
                let _ = render(tree, s, c);
            }
            assert!(render_with_limit(tree, DiagramStyle::Standard, Charset::Ascii, 1).is_none());
        }
    }
    assert!(big_hits >= 150 && wide60 >= 50 && wide200 >= 10);

    // 60 random open terms (ctx = 1..=6), including BigUint ranks.
    let mut open_big = 0usize;
    for i in 0..60 {
        let ctx = 1 + (i as u64 % 6);
        let apps = 1 + (rng.range(18) as usize);
        let tree = gen_tree(&mut rng, ctx, apps, if i % 5 == 0 { 10 } else { 3 });
        let rank = lid::encode(&tree, ctx).expect("open encode");
        open_big += usize::from(matches!(rank, Rank::Big(_)));
        rank.decode(ctx, &mut decoded).expect("open decode");
        assert_eq!(decoded, tree, "open ctx={ctx} #{i}");
    }
    assert!(open_big >= 10);
}

#[test]
fn fuzz_cross_engine_parity_and_prover_soundness() {
    let mut rng = SplitMix64(0x51A7_C0DE_0000_0002);
    let mut engine = Engine::default();
    let limits = Limits {
        context: 0,
        steps: 256,
        nodes: 2048,
    };
    let tiny = TreeProveOpts {
        max_steps: 1,
        max_nodes: 8,
        dev_rounds: 2,
        grammar_work: 1_024,
        ..Default::default()
    };

    let (mut norm_n, mut dag_n, mut comp_n) = (0usize, 0usize, 0usize);
    let mut nf_tree = Vec::new();
    for i in 0..320usize {
        let apps = 1 + (rng.range(14) as usize);
        let tree = gen_tree(&mut rng, 0, apps, if i % 16 == 0 { 10 } else { 3 });
        let Some((Status::Normal, steps)) = engine.normalize_tree(&tree, limits, &mut nf_tree)
        else {
            continue;
        };
        norm_n += 1;

        if let Some(dag) = engine.normalize_dag_tree(&tree, 0, 100_000) {
            assert_eq!((dag.steps, dag.nodes), (steps, nf_tree.len() as u64));
            if nf_tree.len() <= 80 {
                let root = (dag.terms.len() - 1) as u32;
                assert_eq!(
                    lid::encode_dag(&dag.terms, root, 0),
                    lid::encode(&nf_tree, 0)
                );
            }
            dag_n += 1;
        }
        let budget = Budget {
            work: 64_000,
            bits: 2048,
        };
        if let Some(comp) = engine.normalize_compact_tree(&tree, 0, budget) {
            let exp = tree_to_unitary_tape(&nf_tree, 0);
            assert_eq!(comp.prefix(exp.len() + 1, 500_000), Some(exp));
            assert_eq!(comp.nodes, BigUint::from(nf_tree.len() as u64));
            let lams: u64 = nf_tree.iter().map(|n| n.k).sum();
            assert_eq!(comp.binders, BigUint::from(lams));
            if let Some(cs) = comp.steps {
                assert_eq!(cs, BigUint::from(steps));
            }
            comp_n += 1;
        }

        // Soundness: NO normalizing term is ever certified divergent by any prover!
        if norm_n <= 18 {
            assert!(!matches!(
                prove_tree(&tree, &tiny),
                TreeProof::Divergent { .. }
            ));
        }
        if norm_n <= 12 && tree.len() <= 20 {
            assert!(synth_safe_nodes(&tree, 1).is_none());
        }
        if norm_n <= 40 {
            assert!(find_unitary_nodes(&tree, 2).is_none());
            assert!(find_pattern_nodes(&tree, false).is_none());
            assert!(find_rate_nodes(&tree, 3).is_none());
            assert!(find_scheme_nodes(&tree, 32, 512, false).is_none());
        }
    }
    assert!(norm_n >= 200 && dag_n >= 200 && comp_n >= 200);
}

#[derive(Default)]
struct BlcBatch {
    seen: HashSet<String>,
    tmap: BTreeMap<String, usize>,
    tlines: Vec<String>,
    clines: Vec<String>,
}

impl BlcBatch {
    fn push(&mut self, bits: &str, cert: &TreeCert) {
        if !self.seen.insert(bits.to_owned()) {
            return;
        }
        match cert {
            TreeCert::TableOrPeriodic {
                catalog,
                rounds,
                kind: ProofKind::Table(idx),
                paths,
            } => {
                let tbl = match catalog {
                    TableCatalog::Curated => &tables::catalog()[*idx],
                    TableCatalog::Extended => &extended_tables()[*idx],
                };
                let tline = format_lean_table(tbl);
                let tid = *self.tmap.entry(tline.clone()).or_insert_with(|| {
                    self.tlines.push(tline);
                    self.tlines.len() - 1
                });
                let tail = if paths.is_empty() {
                    String::new()
                } else {
                    format!(" {}", paths.join(" "))
                };
                self.clines.push(format!("B {bits} {rounds} {tid}{tail}"));
            }
            other => self.clines.push(other.format_blc(bits)),
        }
    }
}

#[test]
fn fuzz_batched_lean_blc_verify_and_mutation_rejection() {
    let mut rng = SplitMix64(0x51A7_C0DE_0000_0003);
    let opts = TreeProveOpts::default();
    let mut batch = BlcBatch::default();

    for i in 0..80usize {
        let tree = gen_tree(&mut rng, 0, 1 + (i % 7), 3);
        let bits = blc::format_blc(&tree).expect("blc");
        match prove_tree(&tree, &opts) {
            TreeProof::Normal { cert: Some(c), .. } | TreeProof::Divergent { cert: c } => {
                batch.push(&bits, &c);
            }
            _ => {}
        }
    }

    let wrap = |n: usize, body: &str| {
        let t = parse_lam(&format!("{}{body}", r"\a. ".repeat(n))).unwrap();
        let b = blc::format_blc(&t).unwrap();
        (t, b)
    };
    let (t_bn, b_bn) = wrap(32, r"(\x. x) (\y. y)");
    if let TreeProof::Normal { cert: Some(c), .. } = prove_tree(&t_bn, &opts) {
        batch.push(&b_bn, &c);
    }
    let (t_bt, b_bt) = wrap(26, r"(\x. x x) (\x. x x)");
    if let TreeProof::Divergent { cert } = prove_tree(&t_bt, &opts) {
        batch.push(&b_bt, &cert);
    }
    let (_, b_per) = wrap(27, r"(\x. x x) (\x. x x)");
    batch.push(
        &b_per,
        &TreeCert::TableOrPeriodic {
            catalog: TableCatalog::Curated,
            rounds: 0,
            kind: ProofKind::Periodic(1),
            paths: Vec::new(),
        },
    );

    let mut arena = RouteArena::default();
    for (body, mode) in [
        (r"(\x. x x) (\x. x x)", RouteMode::HeadLinear),
        (r"(\x y. x x) (\x y. x x)", RouteMode::BestFirst),
    ] {
        let (t, b) = wrap(28, body);
        let root = arena.load_nodes(&t).unwrap();
        if let Some(RouteOutcome::Route(r)) = arena.find(0, root, mode, 64, 512, &[]) {
            batch.push(&b, &TreeCert::Route(r));
        }
    }

    let mut buf = Vec::new();
    for (n, f) in [(100_809_177u64, true), (5_877_801, false)] {
        lid::decode(n, 0, &mut buf).unwrap();
        let c = if f {
            TreeCert::Pattern(find_pattern(n, false).unwrap())
        } else {
            TreeCert::Rate(find_rate(n, 6).unwrap())
        };
        batch.push(&blc::format_blc(&buf).unwrap(), &c);
    }
    let (t_bs, b_bs) = wrap(22, r"(\x y. x x (y y)) (\x y. x x (y y)) (\z. z)");
    let bs = TreeCert::Scheme(find_scheme_nodes(&t_bs, 64, 2048, false).unwrap());
    batch.push(&b_bs, &bs);

    for tag in ["BN ", "B ", "BH ", "BR ", "BP ", "BA ", "BS "] {
        assert!(
            batch.clines.iter().any(|l| l.starts_with(tag)),
            "missing {tag}"
        );
    }
    let payload: String = batch
        .tlines
        .iter()
        .chain(&batch.clines)
        .map(|l| format!("{l}\n"))
        .collect();
    let Some(out) = run_lean_blc(&payload, Some(batch.clines.len())) else {
        eprintln!("skipping live Lean BLC fuzz verification: limb_verify not built");
        return;
    };
    assert!(
        out.status.success(),
        "{}",
        String::from_utf8_lossy(&out.stderr)
    );

    let omega_t = "T 1 0 1 0 -1 0 0 1 1 0 1 2 2 2 1";
    for (tag, bad) in [
        ("BN", format!("BN {b_bn} 0010 r\n")),
        ("B-tbl", format!("{omega_t}\nB {b_bn} 0 0\n")),
        ("B-per", format!("B {b_bn} 0 -1\n")),
        ("BH", format!("BH {b_bn} 0 r\n")),
        ("BR", format!("BR {b_bn} 0 r\n")),
        ("BP", format!("BP {b_bn} H - - 1\n")),
        ("BA", format!("BA {b_bn} - 32 0 0 1 0\n")),
        (
            "BS",
            format!("BS H {b_bn} - r r aallaav1v1av0v0llaav1v1av0v0v0 lv0 r0,r r av0v0\n"),
        ),
    ] {
        let rej = run_lean_blc(&bad, None).expect("limb_verify available");
        assert!(!rej.status.success(), "accepted {tag}");
    }
}
