//! Immutable `wasm32`-clean reader for `NL-classes-1` equivalence-class indices.

use super::format::{ClassesError, Fact, FormsTable, Manifest, NEG};
use super::manifest::read_u32_le;
use super::sha256::sha256_hex;
use limb_codec::Rank;

/// Immutable verified reader over `clases.bin`, `formas.bin`, and `manifest.json`.
///
/// Generic over any byte buffer `B: AsRef<[u8]>` (`Vec<u8>`, `&[u8]`, `Box<[u8]>`, etc.),
/// keeping core completely independent of OS filesystem and `mmap` APIs.
#[derive(Clone, Debug)]
pub struct ClassIndex<B: AsRef<[u8]>> {
    manifest: Manifest,
    index: B,
    forms: FormsTable,
}

impl<B: AsRef<[u8]>> ClassIndex<B> {
    /// Construct a verified `ClassIndex` after checking manifest invariants and SHA-256 digests.
    pub fn from_parts(
        manifest: Manifest,
        index_bytes: B,
        forms_bytes: Vec<u8>,
    ) -> Result<Self, ClassesError> {
        manifest.validate()?;
        let data = index_bytes.as_ref();
        let expected_len = (manifest.limit as usize)
            .checked_mul(4)
            .ok_or_else(|| ClassesError::InvalidFormat("clases.bin byte length overflow".into()))?;
        if data.len() != expected_len {
            return Err(ClassesError::InvalidFormat(format!(
                "clases.bin length {} != expected {expected_len}",
                data.len()
            )));
        }
        let actual_index = sha256_hex(data);
        if actual_index != manifest.index_sha256 {
            return Err(ClassesError::DigestMismatch {
                artifact: "clases.bin",
                expected: manifest.index_sha256,
                actual: actual_index,
            });
        }
        let actual_forms = sha256_hex(&forms_bytes);
        if actual_forms != manifest.outputs_sha256 {
            return Err(ClassesError::DigestMismatch {
                artifact: "formas.bin",
                expected: manifest.outputs_sha256,
                actual: actual_forms,
            });
        }
        let forms = FormsTable::parse(manifest.limit, forms_bytes)?;
        Ok(Self {
            manifest,
            index: index_bytes,
            forms,
        })
    }

    pub fn manifest(&self) -> &Manifest {
        &self.manifest
    }

    pub fn limit(&self) -> u32 {
        self.manifest.limit
    }

    pub fn digest(&self) -> &str {
        &self.manifest.index_sha256
    }

    #[inline]
    fn word_at(&self, n: u32) -> Result<u32, ClassesError> {
        if n >= self.manifest.limit {
            return Err(ClassesError::OutOfBounds {
                lid: n,
                limit: self.manifest.limit,
            });
        }
        let offset = (n as usize) * 4;
        read_u32_le(&self.index.as_ref()[offset..offset + 4])
            .ok_or_else(|| ClassesError::InvalidFormat("clases.bin truncated".into()))
    }

    /// Look up the equivalence-class representative and normalization sign for `n`.
    pub fn get(&self, n: u32) -> Result<Fact, ClassesError> {
        let word = self.word_at(n)?;
        Ok(Fact {
            representative: word & !NEG,
            has_normal_form: word < NEG,
        })
    }

    /// Return the explicit normal LID for `n`, or `None` if `n` diverges or has a compact form.
    pub fn normal_lid(&self, n: u32) -> Result<Option<Rank>, ClassesError> {
        let fact = self.get(n)?;
        if !fact.has_normal_form {
            return Ok(None);
        }
        self.forms.normal_lid(fact.representative)
    }

    /// Decide beta-equivalence between `left` and `right` within `[0, limit)`.
    ///
    /// - `Ok(Some(true))`: provably beta-equivalent (same class representative).
    /// - `Ok(Some(false))`: provably inequivalent (opposite signs, or distinct positive classes).
    /// - `Ok(None)`: undecided (distinct negative components).
    pub fn equivalent(&self, left: u32, right: u32) -> Result<Option<bool>, ClassesError> {
        let a = self.get(left)?;
        let b = self.get(right)?;
        if a.representative == b.representative {
            return Ok(Some(true));
        }
        if a.has_normal_form != b.has_normal_form || a.has_normal_form {
            return Ok(Some(false));
        }
        Ok(None)
    }

    /// Copy a contiguous range `[start, start + count)` of raw LE `u32` words.
    pub fn words(&self, start: u32, count: u32) -> Result<Vec<u32>, ClassesError> {
        let end = start.checked_add(count).ok_or(ClassesError::OutOfBounds {
            lid: u32::MAX,
            limit: self.manifest.limit,
        })?;
        if end > self.manifest.limit {
            return Err(ClassesError::OutOfBounds {
                lid: end,
                limit: self.manifest.limit,
            });
        }
        let slice = &self.index.as_ref()[(start as usize) * 4..(end as usize) * 4];
        let mut out = Vec::with_capacity(count as usize);
        for chunk in slice.as_chunks::<4>().0 {
            out.push(u32::from_le_bytes(*chunk));
        }
        Ok(out)
    }
}
