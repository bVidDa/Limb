//! `limb classes` subcommand — build, independently audit, and query `NL-classes-1` indices.

use limb_codec::Limits;
use limb_index::classes::bridges::{find_bridges, verify_bridges, BridgeConfig};
use limb_index::classes::builder::{BuildConfig, LateInput, DEFAULT_LIMITS};
use limb_index::classes::fs::{audit_dir, build_to_dir, open_dir};
use limb_index::classes::omit::OpenForest;
use std::fs;
use std::path::Path;
use std::time::Instant;

pub fn cmd_classes(args: &[String]) -> Result<(), String> {
    match args.first().map(String::as_str) {
        Some("build") => cmd_build(&args[1..]),
        Some("audit") => cmd_audit(&args[1..]),
        Some("query") => cmd_query(&args[1..]),
        Some("forest") => cmd_forest(&args[1..]),
        Some("bridges") => cmd_bridges(&args[1..]),
        _ => Err(
            "classes requires subcommand:\n\
               limb classes build   --limit <N> --signs <signos.bin> [--late <f> | --late-raw <f>] [--prev-links <f>] --out <dir> [--no-audit]\n\
               limb classes audit   <dir> [--late <tardios.txt>]\n\
               limb classes query   <dir> (<lid> | --equiv <a> <b> | --range <start> <count> | --stats)\n\
               limb classes forest  --limit <N> --signs <signos.bin> --known <known.bin> [--prev-links <f>] --out <dir>\n\
               limb classes bridges --limit <N> --pending <open.txt> --signs <signos.bin> --known <known.bin> --out <links.txt> [--shortest] [--cap 64] [--extra-cap 16]"
                .to_owned(),
        ),
    }
}

fn parse_raw_lids(text: &str) -> Result<Vec<u32>, String> {
    let mut lids = Vec::new();
    for line in text.lines() {
        let s = line.trim();
        if s.is_empty() {
            continue;
        }
        let first = s.split_whitespace().next().ok_or("empty raw late line")?;
        let n: u32 = first
            .parse()
            .map_err(|_| format!("invalid late LID: {first}"))?;
        lids.push(n);
    }
    lids.sort_unstable();
    lids.dedup();
    Ok(lids)
}

fn cmd_build(args: &[String]) -> Result<(), String> {
    let mut limit: Option<u32> = None;
    let mut signs_path: Option<&str> = None;
    let mut late_path: Option<&str> = None;
    let mut late_raw_path: Option<&str> = None;
    let mut prev_links_path: Option<&str> = None;
    let mut out_dir: Option<&str> = None;
    let mut steps = DEFAULT_LIMITS.steps;
    let mut nodes = DEFAULT_LIMITS.nodes;
    let mut self_audit = true;

    let mut i = 0;
    while i < args.len() {
        match args[i].as_str() {
            "--limit" => {
                i += 1;
                limit = Some(
                    args.get(i)
                        .ok_or("missing --limit")?
                        .parse()
                        .map_err(|_| "invalid --limit")?,
                );
            }
            "--signs" => {
                i += 1;
                signs_path = Some(args.get(i).ok_or("missing --signs")?);
            }
            "--late" => {
                i += 1;
                late_path = Some(args.get(i).ok_or("missing --late")?);
            }
            "--late-raw" => {
                i += 1;
                late_raw_path = Some(args.get(i).ok_or("missing --late-raw")?);
            }
            "--prev-links" => {
                i += 1;
                prev_links_path = Some(args.get(i).ok_or("missing --prev-links")?);
            }
            "--out" => {
                i += 1;
                out_dir = Some(args.get(i).ok_or("missing --out")?);
            }
            "--steps" => {
                i += 1;
                steps = args
                    .get(i)
                    .ok_or("missing --steps")?
                    .parse()
                    .map_err(|_| "invalid --steps")?;
            }
            "--nodes" => {
                i += 1;
                nodes = args
                    .get(i)
                    .ok_or("missing --nodes")?
                    .parse()
                    .map_err(|_| "invalid --nodes")?;
            }
            "--no-audit" => self_audit = false,
            other => return Err(format!("unknown classes build flag: {other}")),
        }
        i += 1;
    }

    if late_path.is_some() && late_raw_path.is_some() {
        return Err("specify at most one of --late and --late-raw".to_owned());
    }
    let limit = limit.ok_or("classes build requires --limit <N>")?;
    let signs_path = signs_path.ok_or("classes build requires --signs <signos.bin>")?;
    let out_dir = out_dir.ok_or("classes build requires --out <dir>")?;

    let signs = fs::read(signs_path).map_err(|e| format!("read signs failed: {e}"))?;
    let late_text = late_path
        .map(|p| fs::read_to_string(p).map_err(|e| format!("read late failed: {e}")))
        .transpose()?;
    let raw_lids = late_raw_path
        .map(|p| {
            let s = fs::read_to_string(p).map_err(|e| format!("read late-raw failed: {e}"))?;
            parse_raw_lids(&s)
        })
        .transpose()?;
    let extra_links = prev_links_path
        .map(|p| fs::read_to_string(p).map_err(|e| format!("read prev-links failed: {e}")))
        .transpose()?;

    let late = match (&late_text, &raw_lids) {
        (Some(s), None) => LateInput::Resolved(s.as_str()),
        (None, Some(lids)) => LateInput::Raw(lids.as_slice()),
        (None, None) => LateInput::Resolved(""),
        _ => unreachable!(),
    };

    let mut cfg = BuildConfig::new(limit, &signs, late);
    cfg.extra_links = extra_links.as_deref();
    cfg.limits = Limits {
        context: 0,
        steps,
        nodes,
    };

    let t0 = Instant::now();
    let manifest = build_to_dir(Path::new(out_dir), &cfg, self_audit)
        .map_err(|e| format!("classes build failed: {e}"))?;
    println!(
        "format={} limit={} positive_classes={} negative_components={} links={} audited={} time={:.3}s out={out_dir}",
        manifest.format,
        manifest.limit,
        manifest.positive_classes,
        manifest.negative_components,
        manifest.links,
        self_audit,
        t0.elapsed().as_secs_f64()
    );
    Ok(())
}

fn cmd_audit(args: &[String]) -> Result<(), String> {
    let dir = args.first().ok_or("classes audit requires <dir>")?;
    let mut late_path: Option<&str> = None;
    let mut i = 1;
    while i < args.len() {
        match args[i].as_str() {
            "--late" => {
                i += 1;
                late_path = Some(args.get(i).ok_or("missing --late")?);
            }
            other => return Err(format!("unknown classes audit flag: {other}")),
        }
        i += 1;
    }
    let late_text = late_path
        .map(|p| fs::read_to_string(p).map_err(|e| format!("read late failed: {e}")))
        .transpose()?;
    let t0 = Instant::now();
    let report = audit_dir(Path::new(dir), late_text.as_deref())
        .map_err(|e| format!("classes audit failed: {e}"))?;
    println!(
        "AUDIT OK positives={} positive_roots={} late={} negatives={} negative_components={} links={} time={:.3}s",
        report.positives.positives,
        report.positives.roots,
        report.positives.late,
        report.links.neg_count,
        report.links.neg_components,
        report.links.links,
        t0.elapsed().as_secs_f64()
    );
    Ok(())
}

fn cmd_query(args: &[String]) -> Result<(), String> {
    let dir = args
        .first()
        .ok_or("classes query requires <dir> (<lid> | --equiv <a> <b> | --range <start> <count> | --stats)")?;
    let idx = open_dir(Path::new(dir)).map_err(|e| format!("open classes failed: {e}"))?;
    match args.get(1).map(String::as_str) {
        Some("--stats") => {
            let m = idx.manifest();
            println!(
                "format={} limit={} positive_classes={} negative_components={} links={} index_sha256={}",
                m.format, m.limit, m.positive_classes, m.negative_components, m.links, m.index_sha256
            );
        }
        Some("--equiv") => {
            let a: u32 = args
                .get(2)
                .ok_or("--equiv requires <a> <b>")?
                .parse()
                .map_err(|_| "invalid <a>")?;
            let b: u32 = args
                .get(3)
                .ok_or("--equiv requires <a> <b>")?
                .parse()
                .map_err(|_| "invalid <b>")?;
            let eq = idx.equivalent(a, b).map_err(|e| format!("{e}"))?;
            println!("a={a} b={b} equivalent={eq:?}");
        }
        Some("--range") => {
            let start: u32 = args
                .get(2)
                .ok_or("--range requires <start> <count>")?
                .parse()
                .map_err(|_| "invalid <start>")?;
            let count: u32 = args
                .get(3)
                .ok_or("--range requires <start> <count>")?
                .parse()
                .map_err(|_| "invalid <count>")?;
            let words = idx.words(start, count).map_err(|e| format!("{e}"))?;
            println!("start={start} count={} words={words:?}", words.len());
        }
        Some(lid_str) => {
            let lid: u32 = lid_str
                .parse()
                .map_err(|_| format!("invalid lid: {lid_str}"))?;
            let fact = idx.get(lid).map_err(|e| format!("{e}"))?;
            let normal_lid = idx.normal_lid(lid).map_err(|e| format!("{e}"))?;
            println!(
                "lid={lid} representative={} has_normal_form={} normal_lid={normal_lid:?}",
                fact.representative, fact.has_normal_form
            );
        }
        None => return Err("classes query requires <lid>, --equiv, --range, or --stats".to_owned()),
    }
    Ok(())
}

fn cmd_forest(args: &[String]) -> Result<(), String> {
    let (mut limit, mut signs_p, mut known_p, mut prev_p, mut out_dir) =
        (None, None, None, None, None);
    let mut i = 0;
    while i < args.len() {
        match args[i].as_str() {
            "--limit" => {
                i += 1;
                limit = Some(
                    args.get(i)
                        .ok_or("missing --limit")?
                        .parse::<u32>()
                        .map_err(|_| "invalid --limit")?,
                );
            }
            "--signs" => {
                i += 1;
                signs_p = Some(args.get(i).ok_or("missing --signs")?);
            }
            "--known" => {
                i += 1;
                known_p = Some(args.get(i).ok_or("missing --known")?);
            }
            "--prev-links" => {
                i += 1;
                prev_p = Some(args.get(i).ok_or("missing --prev-links")?);
            }
            "--out" => {
                i += 1;
                out_dir = Some(args.get(i).ok_or("missing --out")?);
            }
            other => return Err(format!("unknown classes forest flag: {other}")),
        }
        i += 1;
    }
    let limit = limit.ok_or("classes forest requires --limit <N>")?;
    let signs = fs::read(signs_p.ok_or("classes forest requires --signs")?)
        .map_err(|e| format!("read signs failed: {e}"))?;
    let known = fs::read(known_p.ok_or("classes forest requires --known")?)
        .map_err(|e| format!("read known failed: {e}"))?;
    let extra = prev_p
        .map(|p| fs::read_to_string(p).map_err(|e| format!("read prev-links failed: {e}")))
        .transpose()?;
    let out_dir = out_dir.ok_or("classes forest requires --out <dir>")?;

    let t0 = Instant::now();
    let forest = OpenForest::new(limit, &signs, &known, extra.as_deref())
        .map_err(|e| format!("forest build failed: {e}"))?;
    let out = forest.into_output();
    fs::create_dir_all(out_dir).map_err(|e| format!("mkdir failed: {e}"))?;
    fs::write(Path::new(out_dir).join("enlaces.txt"), &out.links)
        .map_err(|e| format!("write enlaces.txt failed: {e}"))?;
    let mut closed_buf = String::new();
    for (lid, is_neg, line) in &out.resolved_open {
        let sign = if *is_neg { "neg" } else { "pos" };
        closed_buf.push_str(&format!("{lid} {sign} {line}\n"));
    }
    fs::write(Path::new(out_dir).join("resolved_open.txt"), &closed_buf)
        .map_err(|e| format!("write resolved_open.txt failed: {e}"))?;
    println!(
        "FOREST OK limit={limit} negative_components={} open_components={} resolved_open={} time={:.3}s out={out_dir}",
        out.negative_components,
        out.open_components,
        out.resolved_open.len(),
        t0.elapsed().as_secs_f64()
    );
    Ok(())
}

fn cmd_bridges(args: &[String]) -> Result<(), String> {
    let (mut limit, mut pending_p, mut signs_p, mut known_p, mut out_p) =
        (None, None, None, None, None);
    let mut cfg = BridgeConfig::default();
    let mut i = 0;
    while i < args.len() {
        match args[i].as_str() {
            "--limit" => {
                i += 1;
                limit = Some(
                    args.get(i)
                        .ok_or("missing --limit")?
                        .parse::<u32>()
                        .map_err(|_| "invalid --limit")?,
                );
            }
            "--pending" => {
                i += 1;
                pending_p = Some(args.get(i).ok_or("missing --pending")?);
            }
            "--signs" => {
                i += 1;
                signs_p = Some(args.get(i).ok_or("missing --signs")?);
            }
            "--known" => {
                i += 1;
                known_p = Some(args.get(i).ok_or("missing --known")?);
            }
            "--out" => {
                i += 1;
                out_p = Some(args.get(i).ok_or("missing --out")?);
            }
            "--shortest" => {
                cfg = BridgeConfig::smallest_default();
            }
            "--cap" => {
                i += 1;
                cfg.cap = args
                    .get(i)
                    .ok_or("missing --cap")?
                    .parse()
                    .map_err(|_| "invalid --cap")?;
            }
            "--extra-cap" => {
                i += 1;
                cfg.extra_anchor_cap = args
                    .get(i)
                    .ok_or("missing --extra-cap")?
                    .parse()
                    .map_err(|_| "invalid --extra-cap")?;
            }
            other => return Err(format!("unknown classes bridges flag: {other}")),
        }
        i += 1;
    }
    let limit = limit.ok_or("classes bridges requires --limit <N>")?;
    let pending_text = fs::read_to_string(pending_p.ok_or("classes bridges requires --pending")?)
        .map_err(|e| format!("read pending failed: {e}"))?;
    let pending = parse_raw_lids(&pending_text)?;
    let signs = fs::read(signs_p.ok_or("classes bridges requires --signs")?)
        .map_err(|e| format!("read signs failed: {e}"))?;
    let known = fs::read(known_p.ok_or("classes bridges requires --known")?)
        .map_err(|e| format!("read known failed: {e}"))?;
    let out_p = out_p.ok_or("classes bridges requires --out <links.txt>")?;

    // Collect resolved negative LIDs (non-trivial anchors) under limit.
    let mut resolved = Vec::new();
    for n in 0..limit {
        let byte = (n / 8) as usize;
        let mask = 1u8 << (n % 8);
        if (known[byte] & mask) != 0 && (signs[byte] & mask) != 0 {
            resolved.push(n);
        }
    }
    let t0 = Instant::now();
    let bridges = find_bridges(limit, &pending, &resolved, &cfg)
        .map_err(|e| format!("find_bridges failed: {e}"))?;
    verify_bridges(&bridges).map_err(|e| format!("verify_bridges failed: {e}"))?;
    if let Some(p) = Path::new(out_p)
        .parent()
        .filter(|p| !p.as_os_str().is_empty())
    {
        fs::create_dir_all(p).map_err(|e| format!("mkdir failed: {e}"))?;
    }
    let mut text = String::new();
    for b in &bridges {
        text.push_str(&b.format_line());
        text.push('\n');
    }
    fs::write(out_p, &text).map_err(|e| format!("write bridges failed: {e}"))?;
    println!(
        "BRIDGES OK pending={} resolved_anchors={} bridges={} time={:.3}s out={out_p}",
        pending.len(),
        resolved.len(),
        bridges.len(),
        t0.elapsed().as_secs_f64()
    );
    Ok(())
}
