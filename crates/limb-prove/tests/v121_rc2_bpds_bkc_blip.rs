//! Integration tests for `Limb-TILC v1.2.1-rc2`:
//! - `BPDS` (`KrivinePds.lean` + `krivine_pds.rs`): `281875257`
//! - `BKC`  (`KConveyor.lean` + `k_conveyor.rs`): `685355049`
//! - `BLIP` (`NonErasingPeel.lean` + `non_erasing_peel.rs`): `676574565` (Mode P), `826817337` (Mode N)

use limb_codec::{blc, lid};
use limb_prove::k_conveyor::find_k_conveyor_nodes;
use limb_prove::krivine_pds::find_krivine_pds_nodes;
use limb_prove::non_erasing_peel::find_non_erasing_peel_nodes;
use std::path::PathBuf;
use std::process::Command;
use std::time::Instant;

const CANARY_BLCS: &[(&str, &str)] = &[
    ("I", "0010"),
    ("c2_c2", "0100000111001110100000011100111010"),
    ("K_I_Omega", "010100001100010010001101000011010"),
    ("omega_K", "01010000110000110100010"),
    ("S_K_K_I", "01010100000001011110100111010000011000001100010"),
];

const CANARY_LIDS: &[u64] = &[3_703_063_497, 3_703_063_689, 523_469_097, 558_284_841];

fn lean_exe() -> PathBuf {
    let fixed =
        PathBuf::from(r"C:\Users\bvidd\.elan\toolchains\leanprover--lean4---v4.37.0\bin\lean.exe");
    if fixed.exists() {
        fixed
    } else {
        PathBuf::from("lean")
    }
}

fn ws_root() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .unwrap()
        .parent()
        .unwrap()
        .to_path_buf()
}

fn run_lean_snippet(name: &str, code: &str) -> (String, u128) {
    let root = ws_root();
    let lean_path = root.join("target").join("lean");
    let tmp = std::env::temp_dir().join(format!("limb_rc2_{name}_{}.lean", std::process::id()));
    std::fs::write(&tmp, code).expect("write temp lean file");
    let t0 = Instant::now();
    let out = Command::new(lean_exe())
        .arg("-R")
        .arg(root.join("lean"))
        .arg(&tmp)
        .env("LEAN_PATH", &lean_path)
        .output()
        .expect("spawn lean.exe");
    let dt = t0.elapsed().as_millis();
    let _ = std::fs::remove_file(&tmp);
    let stdout = String::from_utf8_lossy(&out.stdout).to_string();
    let stderr = String::from_utf8_lossy(&out.stderr).to_string();
    assert!(
        out.status.success(),
        "Lean failed for {name} ({dt}ms):\nstdout:\n{stdout}\nstderr:\n{stderr}"
    );
    (stdout, dt)
}

fn tokens_to_lean_list(line: &str) -> String {
    let quoted: Vec<String> = line
        .split_whitespace()
        .map(|t| format!("\"{t}\""))
        .collect();
    format!("[{}]", quoted.join(", "))
}

#[test]
fn proves_bpds_281875257() {
    let mut nodes = Vec::new();
    lid::decode(281_875_257, 0, &mut nodes).expect("decode 281875257");
    let bits = blc::format_blc(&nodes).expect("blc 281875257");
    let t0 = Instant::now();
    let cert = find_krivine_pds_nodes(&nodes).expect("BPDS missed 281875257");
    let synth_ms = t0.elapsed().as_millis();
    let line = cert.format_blc(&bits);
    assert!(line.starts_with(&format!("BPDS {bits} ")));
    let list_lit = tokens_to_lean_list(&line);
    let lean_src = format!(
        "import Theory.KrivinePds\n\
         open Limb.Theory.KrivinePds\n\
         def certLine : List String := {list_lit}\n\
         #eval verifyBlcKrivinePdsLine certLine\n"
    );
    let (stdout, eval_ms) = run_lean_snippet("bpds_eval", &lean_src);
    assert!(stdout.trim() == "true", "BPDS #eval failed: {stdout}");
    // Full kernel verification via `checkPDS_sound rfl` (zero String primitives in kernel!).
    let asts_l: Vec<String> = cert.asts_blc.iter().map(|b| blc_to_lean_term(b)).collect();
    let fvs_l: Vec<String> = cert
        .fvs
        .iter()
        .map(|v| {
            format!(
                "[{}]",
                v.iter()
                    .map(|x| x.to_string())
                    .collect::<Vec<_>>()
                    .join(",")
            )
        })
        .collect();
    let ops_l: Vec<String> = cert.ops_str.iter().map(|s| op_to_lean(s)).collect();
    let clos_l: Vec<String> = cert
        .clos
        .iter()
        .map(|(n, e)| {
            format!(
                "({n}, [{}])",
                e.iter()
                    .map(|x| x.to_string())
                    .collect::<Vec<_>>()
                    .join(",")
            )
        })
        .collect();
    let clotr_l = cert
        .clo_tr
        .iter()
        .map(|x| x.to_string())
        .collect::<Vec<_>>()
        .join(",");
    let clost_l = cert
        .clo_state
        .iter()
        .map(|x| x.to_string())
        .collect::<Vec<_>>()
        .join(",");
    let pool_l: Vec<String> = cert
        .pool
        .iter()
        .map(|v| {
            format!(
                "[{}]",
                v.iter()
                    .map(|x| x.to_string())
                    .collect::<Vec<_>>()
                    .join(",")
            )
        })
        .collect();
    let eps_l: Vec<String> = cert
        .eps
        .iter()
        .map(|v| {
            format!(
                "[{}]",
                v.iter()
                    .map(|x| x.to_string())
                    .collect::<Vec<_>>()
                    .join(",")
            )
        })
        .collect();
    let trans_l: Vec<String> = cert
        .trans
        .iter()
        .map(|v| {
            format!(
                "[{}]",
                v.iter()
                    .map(|(a, b)| format!("({a},{b})"))
                    .collect::<Vec<_>>()
                    .join(",")
            )
        })
        .collect();
    let lr_l: Vec<String> = cert
        .lam_reach
        .iter()
        .map(|v| {
            format!(
                "[{}]",
                v.iter()
                    .map(|x| x.to_string())
                    .collect::<Vec<_>>()
                    .join(",")
            )
        })
        .collect();
    let appn_l: Vec<String> = cert
        .app_next
        .iter()
        .map(|(a, b)| format!("({a},{b})"))
        .collect();
    let lamf_l: Vec<String> = cert
        .lam_free
        .iter()
        .map(|o| o.map_or_else(|| "none".to_string(), |v| format!("some {v}")))
        .collect();
    let lamp_l: Vec<String> = cert
        .lam_pops
        .iter()
        .map(|v| {
            format!(
                "[{}]",
                v.iter()
                    .map(|(a, b)| format!("({a},{b})"))
                    .collect::<Vec<_>>()
                    .join(",")
            )
        })
        .collect();
    let t_lean = blc_to_lean_term(&bits);
    let kernel_src = format!(
        "import Theory.KrivinePds\n\
         open Limb.Trap Limb.Verify Limb.Theory.KrivinePds\n\
         set_option maxRecDepth 8192\n\
         set_option maxHeartbeats 4000000\n\
         def t281 : Term := {t_lean}\n\
         def c281 : PDSCert where\n\
           asts := [{}]\n\
           fvs := [{}]\n\
           ops := [{}]\n\
           root := {}\n\
           rootCid := {}\n\
           clos := [{}]\n\
           cloTr := [{clotr_l}]\n\
           cloState := [{clost_l}]\n\
           pool := [{}]\n\
           numStates := {}\n\
           eps := [{}]\n\
           trans := [{}]\n\
           lamReach := [{}]\n\
           appNext := [{}]\n\
           lamFree := [{}]\n\
           lamPops := [{}]\n\
         theorem ok_281875257 : ¬ HasNormalForm t281 := checkPDS_sound (c := c281) rfl\n\
         #print axioms ok_281875257\n",
        asts_l.join(", "),
        fvs_l.join(", "),
        ops_l.join(", "),
        cert.root,
        cert.root_cid,
        clos_l.join(", "),
        pool_l.join(", "),
        cert.num_states,
        eps_l.join(", "),
        trans_l.join(", "),
        lr_l.join(", "),
        appn_l.join(", "),
        lamf_l.join(", "),
        lamp_l.join(", ")
    );
    let (kout, lean_ms) = run_lean_snippet("bpds_281875257", &kernel_src);
    println!(
        "BPDS 281875257: synth={synth_ms}ms, eval={eval_ms}ms, kernel={lean_ms}ms, clos={}, states={}",
        cert.clos.len(),
        cert.num_states
    );
    assert!(!kout.contains("sorryAx") && !kout.contains("ofReduceBool"));
    assert!(
        lean_ms < 5000,
        "281875257 kernel verification exceeded 5s cap: {lean_ms}ms"
    );
}

fn blc_to_lean_term(bits: &str) -> String {
    fn go(bs: &[u8], i: &mut usize) -> String {
        if bs[*i] == b'0' && bs[*i + 1] == b'0' {
            *i += 2;
            format!("(Term.lam {})", go(bs, i))
        } else if bs[*i] == b'0' && bs[*i + 1] == b'1' {
            *i += 2;
            let f = go(bs, i);
            let a = go(bs, i);
            format!("(Term.app {f} {a})")
        } else {
            let mut n = 0usize;
            while bs[*i] == b'1' {
                *i += 1;
                n += 1;
            }
            *i += 1;
            format!("(Term.var {})", n - 1)
        }
    }
    let mut i = 0;
    go(bits.as_bytes(), &mut i)
}

fn op_to_lean(s: &str) -> String {
    if let Some(r) = s.strip_prefix('v') {
        format!("PNode.var {r}")
    } else if let Some(r) = s.strip_prefix('l') {
        let mut it = r.split(':');
        let bid = it.next().unwrap();
        let bm = it.next().unwrap();
        let items = if bm == "." {
            String::new()
        } else {
            bm.split(',')
                .map(|x| {
                    if x == "-" {
                        "none".to_string()
                    } else {
                        format!("some {x}")
                    }
                })
                .collect::<Vec<_>>()
                .join(", ")
        };
        format!("PNode.lam {bid} [{items}]")
    } else {
        let r = s.strip_prefix('a').unwrap();
        let ps: Vec<&str> = r.split(':').collect();
        let fm = if ps[1] == "." { "" } else { ps[1] };
        let am = if ps[3] == "." { "" } else { ps[3] };
        format!("PNode.app {} [{fm}] {} [{am}]", ps[0], ps[2])
    }
}

#[test]
fn proves_bkc_685355049() {
    let mut nodes = Vec::new();
    lid::decode(685_355_049, 0, &mut nodes).expect("decode 685355049");
    let bits = blc::format_blc(&nodes).expect("blc 685355049");
    let t0 = Instant::now();
    let cert = find_k_conveyor_nodes(&nodes).expect("BKC missed 685355049");
    let synth_ms = t0.elapsed().as_millis();
    let line = cert.format_blc(&bits);
    assert!(line.starts_with(&format!("BKC {bits} ")));
    let list_lit = tokens_to_lean_list(&line);
    let lean_src = format!(
        "import Theory.KConveyor\n\
         open Limb.Theory.KConveyor\n\
         def certLine : List String := {list_lit}\n\
         #eval verifyBlcKConveyorLine certLine\n"
    );
    let (stdout, eval_ms) = run_lean_snippet("bkc_685355049", &lean_src);
    println!(
        "BKC  685355049: synth={synth_ms}ms, eval={eval_ms}ms, len={}, out={}",
        line.len(),
        stdout.trim()
    );
    assert!(stdout.trim() == "true", "BKC #eval failed: {stdout}");
}

#[test]
fn proves_blip_676574565() {
    let mut nodes = Vec::new();
    lid::decode(676_574_565, 0, &mut nodes).expect("decode 676574565");
    let bits = blc::format_blc(&nodes).expect("blc 676574565");
    let t0 = Instant::now();
    let cert = find_non_erasing_peel_nodes(&nodes).expect("BLIP P missed 676574565");
    let synth_ms = t0.elapsed().as_millis();
    let line = cert.format_blc(&bits);
    assert!(line.starts_with(&format!("BLIP P {bits} ")), "got: {line}");
    let list_lit = tokens_to_lean_list(&line);
    let lean_src = format!(
        "import Theory.NonErasingPeel\n\
         open Limb.Theory.NonErasingPeel\n\
         def certLine : List String := {list_lit}\n\
         #eval verifyBlcNonErasingPeelLine certLine\n"
    );
    let (stdout, eval_ms) = run_lean_snippet("blip_676574565", &lean_src);
    println!(
        "BLIP 676574565: synth={synth_ms}ms, eval={eval_ms}ms, out={}",
        stdout.trim()
    );
    assert!(stdout.trim() == "true", "BLIP P #eval failed: {stdout}");
}

#[test]
fn proves_blip_826817337() {
    let mut nodes = Vec::new();
    lid::decode(826_817_337, 0, &mut nodes).expect("decode 826817337");
    let bits = blc::format_blc(&nodes).expect("blc 826817337");
    let t0 = Instant::now();
    let cert = find_non_erasing_peel_nodes(&nodes).expect("BLIP N missed 826817337");
    let synth_ms = t0.elapsed().as_millis();
    let line = cert.format_blc(&bits);
    assert!(line.starts_with(&format!("BLIP N {bits} ")), "got: {line}");
    let list_lit = tokens_to_lean_list(&line);
    let lean_src = format!(
        "import Theory.NonErasingPeel\n\
         open Limb.Theory.NonErasingPeel\n\
         def certLine : List String := {list_lit}\n\
         #eval verifyBlcNonErasingPeelLine certLine\n"
    );
    let (stdout, eval_ms) = run_lean_snippet("blip_826817337", &lean_src);
    println!(
        "BLIP 826817337: synth={synth_ms}ms, eval={eval_ms}ms, out={}",
        stdout.trim()
    );
    assert!(stdout.trim() == "true", "BLIP N #eval failed: {stdout}");
}

#[test]
fn rejects_all_9_normalizer_canaries_zero_false_positives() {
    for &(name, bits) in CANARY_BLCS {
        let nodes = blc::parse_blc(bits).unwrap_or_else(|| panic!("parse canary {name}"));
        assert!(
            find_krivine_pds_nodes(&nodes).is_none(),
            "BPDS FP on {name}"
        );
        assert!(find_k_conveyor_nodes(&nodes).is_none(), "BKC FP on {name}");
        assert!(
            find_non_erasing_peel_nodes(&nodes).is_none(),
            "BLIP FP on {name}"
        );
    }
    for &id in CANARY_LIDS {
        let mut nodes = Vec::new();
        lid::decode(id, 0, &mut nodes).unwrap_or_else(|| panic!("decode canary LID {id}"));
        assert!(
            find_krivine_pds_nodes(&nodes).is_none(),
            "BPDS FP on LID {id}"
        );
        assert!(
            find_k_conveyor_nodes(&nodes).is_none(),
            "BKC FP on LID {id}"
        );
        assert!(
            find_non_erasing_peel_nodes(&nodes).is_none(),
            "BLIP FP on LID {id}"
        );
    }
    println!("9/9 normalizer canaries cleanly rejected (0 false positives)");
}
