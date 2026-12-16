//! Single-query coverage and the distinct Q0.128 weighting limit.
use std::io::Write;
use std::process::{Command, Stdio};

const LIMB: &str = env!("CARGO_BIN_EXE_limb");

#[test]
fn single_lid_uses_the_same_indexed_proof_as_the_tree_engine() {
    for lid in ["219085353", "400025097"] {
        for deep in [false, true] {
            let mut cmd = Command::new(LIMB);
            cmd.args(["prove", "--lid", lid]);
            if deep {
                cmd.arg("--deep");
            }
            let out = cmd.output().unwrap();
            assert!(out.status.success());
            let text = String::from_utf8(out.stdout).unwrap();
            assert!(text.contains(&format!("status=Divergent lid={lid} kind=indexed_mark")));
            let cert = text.lines().nth(1).unwrap();
            let bits = cert
                .strip_prefix("BIx I ")
                .unwrap()
                .split_whitespace()
                .next()
                .unwrap();
            let mut tree = Vec::new();
            limb_codec::lid::decode(lid.parse().unwrap(), 0, &mut tree).unwrap();
            assert_eq!(bits, limb_codec::blc::format_blc(&tree).unwrap());
        }
    }
}

#[test]
fn unsupported_weights_are_errors_and_rpc_recovers() {
    let mut rpc = Command::new(LIMB)
        .arg("rpc")
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .spawn()
        .unwrap();
    let mut input = rpc.stdin.take().unwrap();
    for bits in [128, 129, 130, 4] {
        let out = Command::new(LIMB)
            .args(["ait", "solomonoff", &bits.to_string(), "--json"])
            .output()
            .unwrap();
        assert_eq!(out.status.success(), bits == 4);
        writeln!(
            input,
            r#"{{"id":1,"method":"ait","params":{{"op":"solomonoff","max_bits":{bits}}}}}"#
        )
        .unwrap();
    }
    drop(input);
    let response = rpc.wait_with_output().unwrap();
    assert!(response.status.success());
    let text = String::from_utf8(response.stdout).unwrap();
    let lines: Vec<_> = text.lines().collect();
    assert_eq!(lines.len(), 4);
    for line in &lines[..3] {
        assert!(
            line.contains("invalid_params") && line.contains("127"),
            "{line}"
        );
    }
    assert!(lines[3].contains(r#""ok":true"#));
}
