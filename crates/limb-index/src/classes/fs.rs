//! Native filesystem persistence, atomic directory staging, and on-disk auditing for `NL-classes-1`.

use super::audit::{audit_links, audit_manifest, audit_positives, verify_totals, AuditReport};
use super::builder::{build, BuildConfig};
use super::format::{parse_late, ClassesError, Manifest};
use super::reader::ClassIndex;
use super::sha256::sha256_hex;
use std::fs::{self, File};
use std::io::{BufReader, BufWriter, Write};
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};

static STAGE_COUNTER: AtomicU64 = AtomicU64::new(0);

struct StageGuard {
    path: PathBuf,
    active: bool,
}

impl StageGuard {
    fn new(path: PathBuf) -> Self {
        Self { path, active: true }
    }

    fn disarm(&mut self) {
        self.active = false;
    }
}

impl Drop for StageGuard {
    fn drop(&mut self) {
        if self.active {
            let _ = fs::remove_dir_all(&self.path);
        }
    }
}

fn write_bytes_closed(path: &Path, bytes: &[u8]) -> Result<(), ClassesError> {
    let file = File::create(path)?;
    let mut writer = BufWriter::with_capacity(1 << 20, file);
    writer.write_all(bytes)?;
    writer.flush()?;
    // Explicitly drop writer and underlying File before returning (important on Windows).
    drop(writer);
    Ok(())
}

fn unique_stage_dir(parent: &Path) -> Result<PathBuf, ClassesError> {
    let pid = std::process::id();
    for _ in 0..1024 {
        let seq = STAGE_COUNTER.fetch_add(1, Ordering::Relaxed);
        let candidate = parent.join(format!(".nl-classes-stage-{pid}-{seq}"));
        match fs::create_dir(&candidate) {
            Ok(()) => return Ok(candidate),
            Err(e) if e.kind() == std::io::ErrorKind::AlreadyExists => continue,
            Err(e) => return Err(e.into()),
        }
    }
    Err(ClassesError::Io(std::io::Error::new(
        std::io::ErrorKind::AlreadyExists,
        "unable to allocate unique staging directory",
    )))
}

/// Atomically build an `NL-classes-1` index into `dest` via sibling tempdir staging.
///
/// Refuses to overwrite an existing `dest`. When `self_audit` is `true`, runs the full
/// independent auditor on the staged files before closing all handles and renaming into place.
pub fn build_to_dir(
    dest: &Path,
    config: &BuildConfig<'_>,
    self_audit: bool,
) -> Result<Manifest, ClassesError> {
    if dest.exists() {
        return Err(ClassesError::Io(std::io::Error::new(
            std::io::ErrorKind::AlreadyExists,
            format!("destination '{}' already exists", dest.display()),
        )));
    }
    let parent = dest
        .parent()
        .filter(|p| !p.as_os_str().is_empty())
        .unwrap_or_else(|| Path::new("."));
    fs::create_dir_all(parent)?;

    let stage_dir = unique_stage_dir(parent)?;
    let mut guard = StageGuard::new(stage_dir.clone());

    let output = build(config)?;
    write_bytes_closed(&stage_dir.join("signos.bin"), config.signs)?;
    write_bytes_closed(&stage_dir.join("clases.bin"), &output.clases)?;
    write_bytes_closed(&stage_dir.join("formas.bin"), &output.formas)?;
    write_bytes_closed(&stage_dir.join("enlaces.txt"), output.enlaces.as_bytes())?;
    write_bytes_closed(
        &stage_dir.join("manifest.json"),
        output.manifest.to_json().as_bytes(),
    )?;
    if !output.tardios.is_empty() {
        write_bytes_closed(&stage_dir.join("tardios.txt"), output.tardios.as_bytes())?;
    }

    if self_audit {
        audit_dir(&stage_dir, Some(&output.tardios))?;
    }

    // All file handles are dropped; atomic sibling rename works cleanly on Windows and POSIX.
    fs::rename(&stage_dir, dest)?;
    guard.disarm();
    Ok(output.manifest)
}

/// Independently audit an on-disk `NL-classes-1` directory.
///
/// If `late_text` is `None`, reads `tardios.txt` from `dir` if present (otherwise empty).
pub fn audit_dir(dir: &Path, late_text: Option<&str>) -> Result<AuditReport, ClassesError> {
    let manifest_text = fs::read_to_string(dir.join("manifest.json"))?;
    let manifest = Manifest::from_json(&manifest_text)?;
    let signos = fs::read(dir.join("signos.bin"))?;
    let formas = fs::read(dir.join("formas.bin"))?;
    let enlaces = fs::read_to_string(dir.join("enlaces.txt"))?;

    let late_owned;
    let late_str = if let Some(s) = late_text {
        s
    } else {
        let tardios_path = dir.join("tardios.txt");
        if tardios_path.exists() {
            late_owned = fs::read_to_string(tardios_path)?;
            &late_owned
        } else {
            ""
        }
    };
    let late = parse_late(manifest.limit, late_str)?;

    let clases_path = dir.join("clases.bin");
    let positives = {
        let reader = BufReader::with_capacity(1 << 20, File::open(&clases_path)?);
        audit_positives(manifest.limit, &signos, &formas, &late, reader)?
    };
    audit_manifest(
        &manifest,
        &positives.index_sha256,
        &sha256_hex(&formas),
        &sha256_hex(enlaces.as_bytes()),
        &sha256_hex(&signos),
    )?;
    let links = {
        let reader = BufReader::with_capacity(1 << 20, File::open(&clases_path)?);
        audit_links(manifest.limit, &signos, &enlaces, reader)?
    };
    verify_totals(&manifest, &positives, &links)?;
    Ok(AuditReport { positives, links })
}

/// Load and SHA-256-verify an on-disk `NL-classes-1` directory into memory (`Vec<u8>`).
pub fn open_dir(dir: &Path) -> Result<ClassIndex<Vec<u8>>, ClassesError> {
    let manifest_text = fs::read_to_string(dir.join("manifest.json"))?;
    let manifest = Manifest::from_json(&manifest_text)?;
    let clases = fs::read(dir.join("clases.bin"))?;
    let formas = fs::read(dir.join("formas.bin"))?;
    ClassIndex::from_parts(manifest, clases, formas)
}
