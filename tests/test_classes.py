"""Unit tests for the pure-stdlib `limb.classes.ClassIndex` reader."""

from __future__ import annotations

from array import array
from hashlib import sha256
import json
from pathlib import Path
import struct
import sys
import tempfile
import unittest

_PY_ROOT = Path(__file__).resolve().parent.parent / "python"
if str(_PY_ROOT) not in sys.path:
    sys.path.insert(0, str(_PY_ROOT))

from limb.classes import COMPACT_SENTINEL, ClassIndex, Fact, NEG  # noqa: E402


def _build_synthetic_index(
    directory: Path,
) -> tuple[dict[str, object], int, int]:
    """Create a complete valid `NL-classes-1` directory covering all form encodings.

    Layout over limit = 16:
      - 0: self-normal positive (rep 0, normal 0)
      - 1: positive -> rep 0 (normal 0)
      - 2: positive inline internal normal form -> 3 (rep 2, normal 3)
      - 3: positive -> rep 2 (normal 3)
      - 4: positive inline external normal form -> 500 (rep 4, normal 500)
      - 5: positive -> rep 4 (normal 500)
      - 6: positive 64-bit payload normal form >= NEG -> (1 << 33) + 99
      - 7: positive BigUint payload normal form (> 8 bytes) -> (1 << 100) + 777
      - 8: positive compact/symbolic form (0xFFFFFFFF -> normal_lid None)
      - 9: positive -> rep 8 (compact -> normal_lid None)
      - 10: negative component A (rep 10)
      - 11: negative component A (rep 10, linked to 10)
      - 12: negative component B (rep 12)
      - 13: negative component C (rep 13)
      - 14: negative component B (rep 12, linked to 12)
      - 15: self-normal positive (rep 15, normal 15)
    """
    limit = 16
    u64_nf = (1 << 33) + 99
    big_nf = (1 << 100) + 777

    words = [
        0,
        0,
        2,
        2,
        4,
        4,
        6,
        7,
        8,
        8,
        NEG | 10,
        NEG | 10,
        NEG | 12,
        NEG | 13,
        NEG | 12,
        15,
    ]
    clases_bytes = struct.pack(f"<{limit}I", *words)

    payload = bytearray()
    off_u64 = len(payload)
    payload += struct.pack("<I", 8) + u64_nf.to_bytes(8, "little")
    off_big = len(payload)
    big_bytes = big_nf.to_bytes((big_nf.bit_length() + 7) // 8, "little")
    assert len(big_bytes) > 8 and big_bytes[-1] != 0
    payload += struct.pack("<I", len(big_bytes)) + big_bytes

    entries = [
        (2, 3),
        (4, 500),
        (6, NEG | off_u64),
        (7, NEG | off_big),
        (8, COMPACT_SENTINEL),
    ]
    formas = bytearray(struct.pack("<I", len(entries)))
    for r, code in entries:
        formas += struct.pack("<II", r, code)
    formas += payload
    formas_bytes = bytes(formas)

    signs = bytearray((limit + 7) // 8)
    for n in (10, 11, 12, 13, 14):
        signs[n >> 3] |= 1 << (n & 7)
    signs_bytes = bytes(signs)

    enlaces_bytes = b"11 10 r -\n14 12 0 -\n"
    manifest = {
        "format": "NL-classes-1",
        "limit": limit,
        "positive_classes": 7,
        "negative_components": 3,
        "links": 2,
        "index_sha256": sha256(clases_bytes).hexdigest(),
        "outputs_sha256": sha256(formas_bytes).hexdigest(),
        "links_sha256": sha256(enlaces_bytes).hexdigest(),
        "signs_sha256": sha256(signs_bytes).hexdigest(),
    }

    directory.mkdir(parents=True, exist_ok=True)
    (directory / "clases.bin").write_bytes(clases_bytes)
    (directory / "formas.bin").write_bytes(formas_bytes)
    (directory / "signos.bin").write_bytes(signs_bytes)
    (directory / "enlaces.txt").write_bytes(enlaces_bytes)
    (directory / "manifest.json").write_text(
        json.dumps(manifest, indent=2) + "\n", encoding="utf-8"
    )
    return manifest, u64_nf, big_nf


class ClassIndexTests(unittest.TestCase):
    def test_all_positive_negative_compact_and_words(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp) / "idx"
            manifest, u64_nf, big_nf = _build_synthetic_index(root)

            with ClassIndex(root) as idx:
                self.assertEqual(idx.limit, 16)
                self.assertEqual(idx.digest, manifest["index_sha256"])

                # Self-normal and redirected inline positives
                self.assertEqual(idx[0], Fact(0, True))
                self.assertEqual(idx[1], Fact(0, True))
                self.assertEqual(idx.normal_lid(0), 0)
                self.assertEqual(idx.normal_lid(1), 0)
                self.assertEqual(idx.normal_lid(2), 3)
                self.assertEqual(idx.normal_lid(3), 3)
                self.assertEqual(idx.normal_lid(4), 500)
                self.assertEqual(idx.normal_lid(5), 500)
                self.assertEqual(idx.normal_lid(15), 15)

                # Payload 64-bit (>= NEG) and arbitrary-precision BigUint (> 8 bytes)
                self.assertEqual(idx.normal_lid(6), u64_nf)
                self.assertEqual(idx.normal_lid(7), big_nf)

                # Compact / symbolic sentinel -> None
                self.assertEqual(idx[8], Fact(8, True))
                self.assertEqual(idx[9], Fact(8, True))
                self.assertIsNone(idx.normal_lid(8))
                self.assertIsNone(idx.normal_lid(9))

                # Negatives
                self.assertEqual(idx[10], Fact(10, False))
                self.assertEqual(idx[11], Fact(10, False))
                self.assertEqual(idx[12], Fact(12, False))
                self.assertEqual(idx[14], Fact(12, False))
                self.assertIsNone(idx.normal_lid(10))
                self.assertIsNone(idx.normal_lid(11))

                # Equivalence queries
                self.assertIs(idx.equivalent(0, 1), True)
                self.assertIs(idx.equivalent(8, 9), True)
                self.assertIs(idx.equivalent(10, 11), True)
                self.assertIs(idx.equivalent(0, 2), False)
                self.assertIs(idx.equivalent(0, 10), False)
                self.assertIsNone(idx.equivalent(10, 12))

                # words() slice and bounds/type checking
                w = idx.words(8, 5)
                self.assertIsInstance(w, array)
                self.assertEqual(list(w), [8, 8, NEG | 10, NEG | 10, NEG | 12])
                self.assertEqual(list(idx.words(16, 0)), [])
                with self.assertRaises(IndexError):
                    _ = idx[16]
                with self.assertRaises(IndexError):
                    idx.words(15, 2)
                with self.assertRaises(TypeError):
                    _ = idx[True]  # type: ignore[index]
                with self.assertRaises(ValueError):
                    _ = idx[-1]

            # Double-close is safe and closed reader rejects further reads.
            idx.close()
            with self.assertRaises(ValueError):
                _ = idx[0]

    def test_rigid_destinations_overlay(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp) / "idx"
            rigid = Path(tmp) / "rigid"
            manifest, _, _ = _build_synthetic_index(root)

            # Merge negative components 10 and 12 (same rigid target 441), keep 13 distinct (target 883).
            destinos = b"10 441 r\n12 441 0,r\n13 883 r\n"
            rigid_meta = {
                "format": "NL-rigid-1",
                "base": manifest["index_sha256"],
                "sha256": sha256(destinos).hexdigest(),
                "arrivals": 3,
                "distinct": 2,
            }
            rigid.mkdir()
            (rigid / "destinos.txt").write_bytes(destinos)
            (rigid / "manifest.json").write_text(json.dumps(rigid_meta), encoding="utf-8")

            with ClassIndex(root, destinations=rigid) as idx:
                expected_digest = sha256(
                    f"{manifest['index_sha256']}:{rigid_meta['sha256']}".encode("ascii")
                ).hexdigest()
                self.assertEqual(idx.digest, expected_digest)
                self.assertEqual(idx[12], Fact(10, False))
                self.assertEqual(idx[14], Fact(10, False))
                self.assertEqual(idx[13], Fact(13, False))
                self.assertEqual(idx.rigid_lid(14), 441)
                self.assertEqual(idx.rigid_lid(13), 883)
                self.assertIs(idx.equivalent(11, 14), True)
                self.assertIs(idx.equivalent(11, 13), False)
                self.assertEqual(
                    list(idx.words(10, 5)),
                    [NEG | 10, NEG | 10, NEG | 10, NEG | 13, NEG | 10],
                )

            # Tampered overlay fails cleanly and closes mmap (so TemporaryDirectory cleans up on Windows).
            (rigid / "destinos.txt").write_bytes(destinos + b" ")
            with self.assertRaises(ValueError):
                ClassIndex(root, destinations=rigid)

    def test_tamper_detection_and_windows_mmap_cleanup(self) -> None:
        # 1. Corrupt clases.bin
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp) / "idx"
            _build_synthetic_index(root)
            raw = bytearray((root / "clases.bin").read_bytes())
            raw[0] ^= 0x01
            (root / "clases.bin").write_bytes(raw)
            with self.assertRaises(ValueError):
                ClassIndex(root)

        # 2. Corrupt formas.bin
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp) / "idx"
            _build_synthetic_index(root)
            raw = bytearray((root / "formas.bin").read_bytes())
            raw[-1] ^= 0x01
            (root / "formas.bin").write_bytes(raw)
            with self.assertRaises(ValueError):
                ClassIndex(root)

        # 3. Empty/truncated clases.bin
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp) / "idx"
            _build_synthetic_index(root)
            (root / "clases.bin").write_bytes(b"")
            with self.assertRaises(ValueError):
                ClassIndex(root)

        # 4. Bad manifest format
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp) / "idx"
            manifest, _, _ = _build_synthetic_index(root)
            manifest["format"] = "NL-classes-99"
            (root / "manifest.json").write_text(json.dumps(manifest), encoding="utf-8")
            with self.assertRaises(ValueError):
                ClassIndex(root)


if __name__ == "__main__":
    unittest.main()
