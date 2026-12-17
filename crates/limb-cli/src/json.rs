//! Minimal zero-dependency RFC-8259 JSON parser and writer for `limb rpc` and `--json` CLI output.
//!
//! Preserves exact arbitrary-precision integers by storing JSON numbers verbatim as `Num(String)`
//! and serializing `BigUint`/`u128`/`Rank` values as base-10 JSON strings (IEEE-754 safe).

use limb_codec::Rank;
use num_bigint::BigUint;
use std::fmt::Write as _;

/// Maximum permitted nesting depth during JSON parsing.
pub const MAX_JSON_DEPTH: usize = 64;

/// Parsed JSON value preserving exact numeric lexemes.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum JsonValue {
    Null,
    Bool(bool),
    Num(String),
    Str(String),
    Arr(Vec<JsonValue>),
    Obj(Vec<(String, JsonValue)>),
}

impl JsonValue {
    pub fn get(&self, key: &str) -> Option<&Self> {
        let Self::Obj(entries) = self else {
            return None;
        };
        entries.iter().rev().find(|(k, _)| k == key).map(|(_, v)| v)
    }

    pub fn as_str(&self) -> Option<&str> {
        match self {
            Self::Str(s) => Some(s),
            _ => None,
        }
    }

    pub fn as_bool(&self) -> Option<bool> {
        match self {
            Self::Bool(b) => Some(*b),
            _ => None,
        }
    }

    /// Parse a non-negative `u64` from either a JSON integer or a base-10 JSON string.
    pub fn as_u64(&self) -> Result<u64, String> {
        let raw = match self {
            Self::Num(s) | Self::Str(s) => s.as_str(),
            _ => return Err("expected unsigned integer or base-10 string".to_owned()),
        };
        raw.parse::<u64>()
            .map_err(|_| format!("invalid u64 integer: {raw}"))
    }

    /// Parse a non-negative `usize` from either a JSON integer or a base-10 JSON string.
    pub fn as_usize(&self) -> Result<usize, String> {
        let raw = match self {
            Self::Num(s) | Self::Str(s) => s.as_str(),
            _ => return Err("expected unsigned integer or base-10 string".to_owned()),
        };
        raw.parse::<usize>()
            .map_err(|_| format!("invalid usize integer: {raw}"))
    }

    /// Parse an arbitrary-precision non-negative `BigUint` from a JSON integer or base-10 string.
    pub fn as_biguint(&self) -> Result<BigUint, String> {
        let raw = match self {
            Self::Num(s) | Self::Str(s) => s.as_str(),
            _ => return Err("expected non-negative integer or base-10 string".to_owned()),
        };
        if raw.is_empty() || !raw.bytes().all(|b| b.is_ascii_digit()) {
            return Err(format!("invalid non-negative base-10 integer: {raw}"));
        }
        BigUint::parse_bytes(raw.as_bytes(), 10)
            .ok_or_else(|| format!("invalid big integer: {raw}"))
    }

    /// Parse a bijective [`Rank`] from a JSON integer or base-10 string.
    pub fn as_rank(&self) -> Result<Rank, String> {
        Ok(Rank::from(self.as_biguint()?))
    }

    /// Write this JSON value back into a [`JsonBuf`] (used to echo request `id` verbatim).
    pub fn write_to(&self, out: &mut JsonBuf) {
        match self {
            Self::Null => out.raw("null"),
            Self::Bool(b) => out.raw(if *b { "true" } else { "false" }),
            Self::Num(s) => out.raw(s),
            Self::Str(s) => out.str_val(s),
            Self::Arr(xs) => out.arr(|j| {
                for x in xs {
                    j.elem(|e| x.write_to(e));
                }
            }),
            Self::Obj(kvs) => out.obj(|j| {
                for (k, v) in kvs {
                    j.field_raw_fn(k, |e| v.write_to(e));
                }
            }),
        }
    }
}

/// Parse a complete RFC-8259 JSON text into a [`JsonValue`].
pub fn parse(src: &str) -> Result<JsonValue, String> {
    let mut p = Parser {
        bytes: src.as_bytes(),
        pos: 0,
        depth: 0,
    };
    p.skip_ws();
    let val = p.parse_val()?;
    p.skip_ws();
    if p.pos != p.bytes.len() {
        return Err(format!("trailing bytes at offset {}", p.pos));
    }
    Ok(val)
}

struct Parser<'a> {
    bytes: &'a [u8],
    pos: usize,
    depth: usize,
}

impl<'a> Parser<'a> {
    fn peek(&self) -> Option<u8> {
        self.bytes.get(self.pos).copied()
    }

    fn skip_ws(&mut self) {
        while matches!(self.peek(), Some(b' ' | b'\t' | b'\r' | b'\n')) {
            self.pos += 1;
        }
    }

    fn expect(&mut self, tag: &[u8]) -> Result<(), String> {
        if self.bytes.get(self.pos..self.pos + tag.len()) == Some(tag) {
            self.pos += tag.len();
            Ok(())
        } else {
            Err(format!("unexpected token at offset {}", self.pos))
        }
    }

    fn parse_val(&mut self) -> Result<JsonValue, String> {
        self.skip_ws();
        match self.peek() {
            Some(b'n') => {
                self.expect(b"null")?;
                Ok(JsonValue::Null)
            }
            Some(b't') => {
                self.expect(b"true")?;
                Ok(JsonValue::Bool(true))
            }
            Some(b'f') => {
                self.expect(b"false")?;
                Ok(JsonValue::Bool(false))
            }
            Some(b'"') => self.parse_str().map(JsonValue::Str),
            Some(b'[') => self.parse_arr(),
            Some(b'{') => self.parse_obj(),
            Some(b'-' | b'0'..=b'9') => self.parse_num(),
            Some(_) => Err(format!("unexpected byte at offset {}", self.pos)),
            None => Err("unexpected end of JSON input".to_owned()),
        }
    }

    fn parse_arr(&mut self) -> Result<JsonValue, String> {
        self.depth += 1;
        if self.depth > MAX_JSON_DEPTH {
            return Err("JSON nesting depth exceeded".to_owned());
        }
        self.pos += 1;
        self.skip_ws();
        let mut items = Vec::new();
        if self.peek() == Some(b']') {
            self.pos += 1;
            self.depth -= 1;
            return Ok(JsonValue::Arr(items));
        }
        loop {
            items.push(self.parse_val()?);
            self.skip_ws();
            match self.peek() {
                Some(b',') => self.pos += 1,
                Some(b']') => {
                    self.pos += 1;
                    self.depth -= 1;
                    return Ok(JsonValue::Arr(items));
                }
                _ => return Err(format!("expected ',' or ']' at offset {}", self.pos)),
            }
        }
    }

    fn parse_obj(&mut self) -> Result<JsonValue, String> {
        self.depth += 1;
        if self.depth > MAX_JSON_DEPTH {
            return Err("JSON nesting depth exceeded".to_owned());
        }
        self.pos += 1;
        self.skip_ws();
        let mut pairs = Vec::new();
        if self.peek() == Some(b'}') {
            self.pos += 1;
            self.depth -= 1;
            return Ok(JsonValue::Obj(pairs));
        }
        loop {
            self.skip_ws();
            if self.peek() != Some(b'"') {
                return Err(format!("expected object key at offset {}", self.pos));
            }
            let key = self.parse_str()?;
            self.skip_ws();
            if self.peek() != Some(b':') {
                return Err(format!("expected ':' at offset {}", self.pos));
            }
            self.pos += 1;
            let val = self.parse_val()?;
            pairs.push((key, val));
            self.skip_ws();
            match self.peek() {
                Some(b',') => self.pos += 1,
                Some(b'}') => {
                    self.pos += 1;
                    self.depth -= 1;
                    return Ok(JsonValue::Obj(pairs));
                }
                _ => return Err(format!("expected ',' or '}}' at offset {}", self.pos)),
            }
        }
    }

    fn parse_hex4(&mut self) -> Result<u16, String> {
        let slice = self
            .bytes
            .get(self.pos..self.pos + 4)
            .ok_or_else(|| "truncated \\u escape".to_owned())?;
        let s = std::str::from_utf8(slice).map_err(|_| "invalid \\u escape")?;
        let v = u16::from_str_radix(s, 16).map_err(|_| format!("invalid hex escape: {s}"))?;
        self.pos += 4;
        Ok(v)
    }

    fn parse_str(&mut self) -> Result<String, String> {
        self.pos += 1; // opening '"'
        let mut out = String::new();
        while let Some(b) = self.peek() {
            if b == b'"' {
                self.pos += 1;
                return Ok(out);
            }
            if b == b'\\' {
                self.pos += 1;
                match self.peek() {
                    Some(b'"') => out.push('"'),
                    Some(b'\\') => out.push('\\'),
                    Some(b'/') => out.push('/'),
                    Some(b'b') => out.push('\x08'),
                    Some(b'f') => out.push('\x0c'),
                    Some(b'n') => out.push('\n'),
                    Some(b'r') => out.push('\r'),
                    Some(b't') => out.push('\t'),
                    Some(b'u') => {
                        self.pos += 1;
                        let u1 = self.parse_hex4()?;
                        let ch = if (0xD800..=0xDBFF).contains(&u1) {
                            self.expect(b"\\u")?;
                            let u2 = self.parse_hex4()?;
                            if !(0xDC00..=0xDFFF).contains(&u2) {
                                return Err("invalid UTF-16 low surrogate".to_owned());
                            }
                            let cp =
                                0x10000 + (((u1 as u32 - 0xD800) << 10) | (u2 as u32 - 0xDC00));
                            char::from_u32(cp).ok_or("invalid Unicode scalar")?
                        } else {
                            char::from_u32(u1 as u32).ok_or("unpaired UTF-16 surrogate")?
                        };
                        out.push(ch);
                        continue;
                    }
                    _ => return Err(format!("invalid escape at offset {}", self.pos)),
                }
                self.pos += 1;
            } else if b < 0x20 {
                return Err(format!("unescaped control char at offset {}", self.pos));
            } else {
                let start = self.pos;
                while self
                    .peek()
                    .is_some_and(|c| c >= 0x20 && c != b'"' && c != b'\\')
                {
                    self.pos += 1;
                }
                let chunk = std::str::from_utf8(&self.bytes[start..self.pos])
                    .map_err(|_| "invalid UTF-8 in JSON string")?;
                out.push_str(chunk);
            }
        }
        Err("unterminated JSON string".to_owned())
    }

    fn parse_num(&mut self) -> Result<JsonValue, String> {
        let start = self.pos;
        if self.peek() == Some(b'-') {
            self.pos += 1;
        }
        match self.peek() {
            Some(b'0') => self.pos += 1,
            Some(b'1'..=b'9') => {
                while matches!(self.peek(), Some(b'0'..=b'9')) {
                    self.pos += 1;
                }
            }
            _ => return Err(format!("invalid number at offset {}", self.pos)),
        }
        if self.peek() == Some(b'.') {
            self.pos += 1;
            if !matches!(self.peek(), Some(b'0'..=b'9')) {
                return Err(format!("invalid fraction at offset {}", self.pos));
            }
            while matches!(self.peek(), Some(b'0'..=b'9')) {
                self.pos += 1;
            }
        }
        if matches!(self.peek(), Some(b'e' | b'E')) {
            self.pos += 1;
            if matches!(self.peek(), Some(b'+' | b'-')) {
                self.pos += 1;
            }
            if !matches!(self.peek(), Some(b'0'..=b'9')) {
                return Err(format!("invalid exponent at offset {}", self.pos));
            }
            while matches!(self.peek(), Some(b'0'..=b'9')) {
                self.pos += 1;
            }
        }
        let s = std::str::from_utf8(&self.bytes[start..self.pos])
            .map_err(|_| "invalid UTF-8 in number")?;
        Ok(JsonValue::Num(s.to_owned()))
    }
}

/// Compact RFC-8259 JSON serializer buffer.
#[derive(Default)]
pub struct JsonBuf {
    buf: String,
    first_stack: Vec<bool>,
}

impl JsonBuf {
    pub fn new() -> Self {
        Self::default()
    }

    pub fn into_string(self) -> String {
        self.buf
    }

    pub fn raw(&mut self, s: &str) {
        self.buf.push_str(s);
    }

    pub fn str_val(&mut self, s: &str) {
        self.buf.push('"');
        for ch in s.chars() {
            match ch {
                '"' => self.buf.push_str("\\\""),
                '\\' => self.buf.push_str("\\\\"),
                '\x08' => self.buf.push_str("\\b"),
                '\x0c' => self.buf.push_str("\\f"),
                '\n' => self.buf.push_str("\\n"),
                '\r' => self.buf.push_str("\\r"),
                '\t' => self.buf.push_str("\\t"),
                c if (c as u32) < 0x20 => {
                    let _ = write!(self.buf, "\\u{:04x}", c as u32);
                }
                c => self.buf.push(c),
            }
        }
        self.buf.push('"');
    }

    fn sep(&mut self) {
        if let Some(first) = self.first_stack.last_mut() {
            if !*first {
                self.buf.push(',');
            }
            *first = false;
        }
    }

    pub fn obj(&mut self, f: impl FnOnce(&mut Self)) {
        self.buf.push('{');
        self.first_stack.push(true);
        f(self);
        self.first_stack.pop();
        self.buf.push('}');
    }

    pub fn arr(&mut self, f: impl FnOnce(&mut Self)) {
        self.buf.push('[');
        self.first_stack.push(true);
        f(self);
        self.first_stack.pop();
        self.buf.push(']');
    }

    pub fn elem(&mut self, f: impl FnOnce(&mut Self)) {
        self.sep();
        f(self);
    }

    pub fn key(&mut self, k: &str) {
        self.sep();
        self.str_val(k);
        self.buf.push(':');
    }

    pub fn field_raw_fn(&mut self, k: &str, f: impl FnOnce(&mut Self)) {
        self.key(k);
        f(self);
    }

    pub fn field_str(&mut self, k: &str, v: &str) {
        self.key(k);
        self.str_val(v);
    }

    pub fn field_opt_str(&mut self, k: &str, v: Option<&str>) {
        self.key(k);
        match v {
            Some(s) => self.str_val(s),
            None => self.buf.push_str("null"),
        }
    }

    pub fn field_bool(&mut self, k: &str, v: bool) {
        self.key(k);
        self.buf.push_str(if v { "true" } else { "false" });
    }

    pub fn field_opt_bool(&mut self, k: &str, v: Option<bool>) {
        self.key(k);
        match v {
            Some(b) => self.buf.push_str(if b { "true" } else { "false" }),
            None => self.buf.push_str("null"),
        }
    }

    pub fn field_u64(&mut self, k: &str, v: u64) {
        self.key(k);
        let _ = write!(self.buf, "{v}");
    }

    pub fn field_u128(&mut self, k: &str, v: u128) {
        self.key(k);
        let _ = write!(self.buf, "{v}");
    }

    pub fn field_usize(&mut self, k: &str, v: usize) {
        self.key(k);
        let _ = write!(self.buf, "{v}");
    }

    /// Serialize `BigUint` / `u128` / `Rank` as an exact base-10 JSON string (IEEE-754 safe).
    pub fn field_big_str(&mut self, k: &str, v: &impl std::fmt::Display) {
        self.key(k);
        self.buf.push('"');
        let _ = write!(self.buf, "{v}");
        self.buf.push('"');
    }

    pub fn field_opt_big_str(&mut self, k: &str, v: Option<&impl std::fmt::Display>) {
        self.key(k);
        match v {
            Some(val) => {
                self.buf.push('"');
                let _ = write!(self.buf, "{val}");
                self.buf.push('"');
            }
            None => self.buf.push_str("null"),
        }
    }

    pub fn field_rank_str(&mut self, k: &str, r: &Rank) {
        match r {
            Rank::Small(n) => self.field_big_str(k, n),
            Rank::Big(n) => self.field_big_str(k, n),
        }
    }

    pub fn field_opt_rank_str(&mut self, k: &str, r: Option<&Rank>) {
        match r {
            Some(rk) => self.field_rank_str(k, rk),
            None => {
                self.key(k);
                self.buf.push_str("null");
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn roundtrip_exact_big_ints_escapes_and_depth_guard() {
        let huge = "1234567890123456789012345678901234567890";
        let raw = format!(r#"{{"id":1,"n":{huge},"s":"{huge}","t":"a\n\"\\b\u03bb"}}"#);
        let v = parse(&raw).unwrap();
        assert_eq!(v.get("n").unwrap().as_biguint().unwrap().to_string(), huge);
        assert_eq!(v.get("s").unwrap().as_biguint().unwrap().to_string(), huge);
        assert_eq!(v.get("t").unwrap().as_str().unwrap(), "a\n\"\\bλ");

        let deep = "[".repeat(MAX_JSON_DEPTH + 1) + &"]".repeat(MAX_JSON_DEPTH + 1);
        assert!(parse(&deep).is_err());

        let mut j = JsonBuf::new();
        j.obj(|b| {
            b.field_str("k", "λ\"\\\n");
            b.field_big_str("q", &u128::MAX);
        });
        let parsed = parse(&j.into_string()).unwrap();
        assert_eq!(parsed.get("k").unwrap().as_str().unwrap(), "λ\"\\\n");
        assert_eq!(
            parsed.get("q").unwrap().as_biguint().unwrap(),
            BigUint::from(u128::MAX)
        );
    }
}
