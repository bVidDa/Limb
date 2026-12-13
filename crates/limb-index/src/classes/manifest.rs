//! Core constants, error types, `Fact`, `Manifest` JSON codec, and bitset helpers for `NL-classes-1`.

use std::fmt;

pub const FORMAT_ID: &str = "NL-classes-1";
pub const NEG: u32 = 1 << 31;
pub const COMPACT_SENTINEL: u32 = u32::MAX;

#[derive(Debug)]
pub enum ClassesError {
    Io(std::io::Error),
    InvalidFormat(String),
    OutOfBounds {
        lid: u32,
        limit: u32,
    },
    DigestMismatch {
        artifact: &'static str,
        expected: String,
        actual: String,
    },
    AuditFailed(String),
    BuildFailed(String),
}

impl fmt::Display for ClassesError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Io(e) => write!(f, "I/O error: {e}"),
            Self::InvalidFormat(msg) => write!(f, "invalid NL-classes-1 format: {msg}"),
            Self::OutOfBounds { lid, limit } => {
                write!(f, "LID {lid} out of bounds for limit {limit}")
            }
            Self::DigestMismatch {
                artifact,
                expected,
                actual,
            } => write!(
                f,
                "SHA-256 mismatch for {artifact}: expected {expected}, got {actual}"
            ),
            Self::AuditFailed(msg) => write!(f, "audit failed: {msg}"),
            Self::BuildFailed(msg) => write!(f, "build failed: {msg}"),
        }
    }
}

impl std::error::Error for ClassesError {
    fn source(&self) -> Option<&(dyn std::error::Error + 'static)> {
        match self {
            Self::Io(e) => Some(e),
            _ => None,
        }
    }
}

impl From<std::io::Error> for ClassesError {
    fn from(e: std::io::Error) -> Self {
        Self::Io(e)
    }
}

/// Summary fact stored for a closed LID inside `[0, limit)`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Fact {
    pub representative: u32,
    pub has_normal_form: bool,
}

/// Metadata manifest (`manifest.json`) for an `NL-classes-1` index.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Manifest {
    pub format: String,
    pub limit: u32,
    pub positive_classes: u32,
    pub negative_components: u32,
    pub links: usize,
    pub index_sha256: String,
    pub outputs_sha256: String,
    pub links_sha256: String,
    pub signs_sha256: String,
}

fn is_sha256_hex(s: &str) -> bool {
    s.len() == 64 && s.bytes().all(|b| matches!(b, b'0'..=b'9' | b'a'..=b'f'))
}

impl Manifest {
    pub fn validate(&self) -> Result<(), ClassesError> {
        if self.format != FORMAT_ID {
            return Err(ClassesError::InvalidFormat(format!(
                "unsupported format '{}', expected '{FORMAT_ID}'",
                self.format
            )));
        }
        if self.limit == 0 || self.limit >= NEG {
            return Err(ClassesError::InvalidFormat(format!(
                "limit {} out of valid range (0, {NEG})",
                self.limit
            )));
        }
        for (name, hex) in [
            ("index_sha256", &self.index_sha256),
            ("outputs_sha256", &self.outputs_sha256),
            ("links_sha256", &self.links_sha256),
            ("signs_sha256", &self.signs_sha256),
        ] {
            if !is_sha256_hex(hex) {
                return Err(ClassesError::InvalidFormat(format!(
                    "invalid SHA-256 hex in {name}"
                )));
            }
        }
        Ok(())
    }

    pub fn to_json(&self) -> String {
        format!(
            "{{\n  \"format\": \"{}\",\n  \"limit\": {},\n  \"positive_classes\": {},\n  \"negative_components\": {},\n  \"links\": {},\n  \"index_sha256\": \"{}\",\n  \"outputs_sha256\": \"{}\",\n  \"links_sha256\": \"{}\",\n  \"signs_sha256\": \"{}\"\n}}\n",
            self.format,
            self.limit,
            self.positive_classes,
            self.negative_components,
            self.links,
            self.index_sha256,
            self.outputs_sha256,
            self.links_sha256,
            self.signs_sha256,
        )
    }

    pub fn from_json(text: &str) -> Result<Self, ClassesError> {
        let mut p = JsonParser::new(text);
        p.skip_ws();
        p.expect(b'{')?;
        let mut format = None;
        let mut limit = None;
        let mut positive_classes = None;
        let mut negative_components = None;
        let mut links = None;
        let mut index_sha256 = None;
        let mut outputs_sha256 = None;
        let mut links_sha256 = None;
        let mut signs_sha256 = None;
        let mut first = true;
        loop {
            p.skip_ws();
            if p.peek() == Some(b'}') {
                p.pos += 1;
                break;
            }
            if !first {
                p.expect(b',')?;
                p.skip_ws();
            }
            first = false;
            let key = p.parse_string()?;
            p.skip_ws();
            p.expect(b':')?;
            p.skip_ws();
            match key.as_str() {
                "format" => set_once(&mut format, p.parse_string()?, "format")?,
                "limit" => set_once(&mut limit, p.parse_u32()?, "limit")?,
                "positive_classes" => {
                    set_once(&mut positive_classes, p.parse_u32()?, "positive_classes")?
                }
                "negative_components" => set_once(
                    &mut negative_components,
                    p.parse_u32()?,
                    "negative_components",
                )?,
                "links" => set_once(&mut links, p.parse_usize()?, "links")?,
                "index_sha256" => set_once(&mut index_sha256, p.parse_string()?, "index_sha256")?,
                "outputs_sha256" => {
                    set_once(&mut outputs_sha256, p.parse_string()?, "outputs_sha256")?
                }
                "links_sha256" => set_once(&mut links_sha256, p.parse_string()?, "links_sha256")?,
                "signs_sha256" => set_once(&mut signs_sha256, p.parse_string()?, "signs_sha256")?,
                other => {
                    return Err(ClassesError::InvalidFormat(format!(
                        "unexpected manifest key '{other}'"
                    )))
                }
            }
        }
        p.skip_ws();
        if p.pos != p.bytes.len() {
            return Err(ClassesError::InvalidFormat(
                "trailing data in manifest.json".into(),
            ));
        }
        let manifest = Self {
            format: req(format, "format")?,
            limit: req(limit, "limit")?,
            positive_classes: req(positive_classes, "positive_classes")?,
            negative_components: req(negative_components, "negative_components")?,
            links: req(links, "links")?,
            index_sha256: req(index_sha256, "index_sha256")?,
            outputs_sha256: req(outputs_sha256, "outputs_sha256")?,
            links_sha256: req(links_sha256, "links_sha256")?,
            signs_sha256: req(signs_sha256, "signs_sha256")?,
        };
        manifest.validate()?;
        Ok(manifest)
    }
}

fn set_once<T>(slot: &mut Option<T>, val: T, key: &str) -> Result<(), ClassesError> {
    if slot.replace(val).is_some() {
        return Err(ClassesError::InvalidFormat(format!(
            "duplicate manifest key '{key}'"
        )));
    }
    Ok(())
}

fn req<T>(slot: Option<T>, key: &str) -> Result<T, ClassesError> {
    slot.ok_or_else(|| ClassesError::InvalidFormat(format!("missing manifest key '{key}'")))
}

struct JsonParser<'a> {
    bytes: &'a [u8],
    pos: usize,
}

impl<'a> JsonParser<'a> {
    fn new(text: &'a str) -> Self {
        Self {
            bytes: text.as_bytes(),
            pos: 0,
        }
    }
    fn peek(&self) -> Option<u8> {
        self.bytes.get(self.pos).copied()
    }
    fn skip_ws(&mut self) {
        while let Some(b) = self.peek() {
            if matches!(b, b' ' | b'\t' | b'\r' | b'\n') {
                self.pos += 1;
            } else {
                break;
            }
        }
    }
    fn expect(&mut self, ch: u8) -> Result<(), ClassesError> {
        if self.peek() == Some(ch) {
            self.pos += 1;
            Ok(())
        } else {
            Err(ClassesError::InvalidFormat(format!(
                "expected '{}' in manifest.json",
                ch as char
            )))
        }
    }
    fn parse_string(&mut self) -> Result<String, ClassesError> {
        self.expect(b'"')?;
        let mut out = String::new();
        while self.pos < self.bytes.len() {
            let b = self.bytes[self.pos];
            self.pos += 1;
            if b == b'"' {
                return Ok(out);
            }
            if b == b'\\' {
                let esc = *self
                    .bytes
                    .get(self.pos)
                    .ok_or_else(|| ClassesError::InvalidFormat("unterminated escape".into()))?;
                self.pos += 1;
                match esc {
                    b'"' => out.push('"'),
                    b'\\' => out.push('\\'),
                    b'/' => out.push('/'),
                    b'n' => out.push('\n'),
                    b'r' => out.push('\r'),
                    b't' => out.push('\t'),
                    _ => {
                        return Err(ClassesError::InvalidFormat(
                            "unsupported JSON escape".into(),
                        ))
                    }
                }
            } else if !(0x20..0x80).contains(&b) {
                return Err(ClassesError::InvalidFormat(
                    "invalid char in JSON string".into(),
                ));
            } else {
                out.push(b as char);
            }
        }
        Err(ClassesError::InvalidFormat(
            "unterminated JSON string".into(),
        ))
    }
    fn parse_u64(&mut self) -> Result<u64, ClassesError> {
        let start = self.pos;
        while let Some(b) = self.peek() {
            if b.is_ascii_digit() {
                self.pos += 1;
            } else {
                break;
            }
        }
        if self.pos == start {
            return Err(ClassesError::InvalidFormat(
                "expected integer in manifest.json".into(),
            ));
        }
        if self.pos - start > 1 && self.bytes[start] == b'0' {
            return Err(ClassesError::InvalidFormat(
                "leading zero in JSON integer".into(),
            ));
        }
        std::str::from_utf8(&self.bytes[start..self.pos])
            .ok()
            .and_then(|s| s.parse::<u64>().ok())
            .ok_or_else(|| ClassesError::InvalidFormat("integer overflow in manifest.json".into()))
    }
    fn parse_u32(&mut self) -> Result<u32, ClassesError> {
        u32::try_from(self.parse_u64()?)
            .map_err(|_| ClassesError::InvalidFormat("u32 overflow in manifest.json".into()))
    }
    fn parse_usize(&mut self) -> Result<usize, ClassesError> {
        usize::try_from(self.parse_u64()?)
            .map_err(|_| ClassesError::InvalidFormat("usize overflow in manifest.json".into()))
    }
}

#[inline]
pub(crate) fn bit(data: &[u8], n: u32) -> bool {
    (data[n as usize / 8] >> (n % 8)) & 1 != 0
}

#[inline]
pub(crate) fn mark(data: &mut [u8], n: u32) {
    data[n as usize / 8] |= 1 << (n % 8);
}

#[inline]
pub(crate) fn read_u32_le(bytes: &[u8]) -> Option<u32> {
    let arr: [u8; 4] = bytes.get(..4)?.try_into().ok()?;
    Some(u32::from_le_bytes(arr))
}

pub(crate) fn validate_signs(limit: u32, signs: &[u8]) -> Result<(), ClassesError> {
    if limit == 0 || limit >= NEG {
        return Err(ClassesError::InvalidFormat(format!(
            "invalid limit {limit}"
        )));
    }
    let expected_len = limit.div_ceil(8) as usize;
    if signs.len() != expected_len {
        return Err(ClassesError::InvalidFormat(format!(
            "signos.bin length {} != expected {expected_len}",
            signs.len()
        )));
    }
    let rem = limit % 8;
    if rem != 0 && (signs[expected_len - 1] >> rem) != 0 {
        return Err(ClassesError::InvalidFormat(
            "non-zero trailing pad bits in signos.bin".into(),
        ));
    }
    Ok(())
}
