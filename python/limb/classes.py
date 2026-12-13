"""Stdlib-only immutable reader for `NL-classes-1` binary equivalence-class indices.

Zero dependency on `limb._native`. Validates SHA-256 digests of `clases.bin` and
`formas.bin` against `manifest.json`, and optionally layers an `NL-rigid-1` rigid
destination overlay.
"""

from __future__ import annotations

from array import array
from bisect import bisect_left
from hashlib import sha256
import json
import mmap
import os
from pathlib import Path
import struct
import sys
from typing import NamedTuple

__all__ = ["ClassIndex", "Fact"]

FORMAT_ID = "NL-classes-1"
RIGID_FORMAT_ID = "NL-rigid-1"
NEG = 1 << 31
COMPACT_SENTINEL = 0xFFFFFFFF


def _nonneg_int(value: object, name: str) -> int:
    if isinstance(value, bool) or not isinstance(value, int):
        raise TypeError(f"{name} must be an integer")
    if value < 0:
        raise ValueError(f"{name} must be non-negative")
    return value


class Fact(NamedTuple):
    """Equivalence-class representative and normalization sign for a closed LID."""

    representative: int
    has_normal_form: bool | None
    normal_lid: int | None = None


def _compare(
    a: Fact,
    b: Fact,
    limit: int,
    index: ClassIndex | None = None,
) -> bool | None:
    if a.representative == b.representative:
        return True
    if a.has_normal_form is not None and b.has_normal_form is not None:
        if a.has_normal_form != b.has_normal_form:
            return False
        if a.has_normal_form and max(a.representative, b.representative) < limit:
            return False
        if (
            not a.has_normal_form
            and index is not None
            and max(a.representative, b.representative) < limit
        ):
            x = index.rigid_lid(a.representative)
            y = index.rigid_lid(b.representative)
            if x is not None and y is not None:
                return x == y
    if a.normal_lid is not None and b.normal_lid is not None:
        return a.normal_lid == b.normal_lid
    return None


class ClassIndex:
    """Immutable memory-mapped reader for an `NL-classes-1` directory."""

    def __init__(
        self,
        directory: str | os.PathLike[str],
        *,
        destinations: str | os.PathLike[str] | None = None,
    ) -> None:
        path = Path(directory)
        meta = json.loads((path / "manifest.json").read_text(encoding="utf-8"))
        self.manifest = meta
        self.limit = _nonneg_int(meta["limit"], "limit")
        if meta.get("format") != FORMAT_ID or not 0 < self.limit < NEG:
            raise ValueError("incompatible NL-classes-1 manifest format or limit")
        self.digest: str = meta["index_sha256"]

        self._forms = (path / "formas.bin").read_bytes()
        if sha256(self._forms).hexdigest() != meta["outputs_sha256"]:
            raise ValueError("formas.bin SHA-256 digest mismatch")
        if len(self._forms) < 4 or array("I").itemsize != 4:
            raise ValueError("incompatible formas.bin header or platform u32 array")
        size = struct.unpack_from("<I", self._forms, 0)[0]
        self._offset = 4 + 8 * size
        if size > self.limit or self._offset > len(self._forms):
            raise ValueError("truncated or invalid formas.bin directory")
        keys = array("I", self._forms[4 : self._offset])
        if sys.byteorder == "big":
            keys.byteswap()
        self._keys = keys[::2]

        self._data: mmap.mmap | None = None
        clases_path = path / "clases.bin"
        with clases_path.open("rb") as f:
            file_size = os.fstat(f.fileno()).st_size
            if file_size != self.limit * 4:
                raise ValueError(
                    f"clases.bin length {file_size} != expected {self.limit * 4}"
                )
            self._data = mmap.mmap(f.fileno(), 0, access=mmap.ACCESS_READ)

        try:
            if sha256(self._data).hexdigest() != self.digest:
                raise ValueError("clases.bin SHA-256 digest mismatch")
            self._aliases: dict[int, int] = {}
            self._rigid: dict[int, int] = {}
            if destinations is not None:
                self._load_destinations(Path(destinations))
        except BaseException:
            self.close()
            raise

    def _load_destinations(self, path: Path) -> None:
        manifest = json.loads((path / "manifest.json").read_text(encoding="utf-8"))
        data = (path / "destinos.txt").read_bytes()
        if (
            manifest.get("format") != RIGID_FORMAT_ID
            or manifest.get("base") != self.digest
            or manifest.get("sha256") != sha256(data).hexdigest()
        ):
            raise ValueError("NL-rigid-1 destinations tampered or mismatched base")
        first: dict[int, int] = {}
        last = -1
        for line in data.splitlines():
            parts = line.split()
            if len(parts) < 3:
                raise ValueError("malformed NL-rigid-1 destination line")
            n, y = int(parts[0]), int(parts[1])
            if n <= last or self[n] != Fact(n, False):
                raise ValueError("expected strictly ascending negative representative")
            last = n
            rep = first.setdefault(y, n)
            self._aliases[n] = rep
            self._rigid[rep] = y
        if len(first) != manifest["distinct"] or len(self._aliases) != manifest["arrivals"]:
            raise ValueError("inconsistent NL-rigid-1 destination counts")
        combined = f"{self.digest}:{manifest['sha256']}".encode("ascii")
        self.digest = sha256(combined).hexdigest()

    def _require_open(self) -> mmap.mmap:
        if self._data is None or self._data.closed:
            raise ValueError("ClassIndex is closed")
        return self._data

    def rigid_lid(self, n: int) -> int | None:
        """Certified rigid destination LID for `n`'s negative class, if loaded."""
        return self._rigid.get(self[n].representative)

    def __getitem__(self, n: int) -> Fact:
        idx = _nonneg_int(n, "lid")
        if idx >= self.limit:
            raise IndexError(idx)
        data = self._require_open()
        word = struct.unpack_from("<I", data, 4 * idx)[0]
        r = word & 0x7FFFFFFF
        return Fact(self._aliases.get(r, r), word < NEG)

    def normal_lid(self, n: int) -> int | None:
        """Explicit normal LID for `n`, or None for divergent / compact normal forms."""
        fact = self[n]
        if not fact.has_normal_form:
            return None
        r = fact.representative
        i = bisect_left(self._keys, r)
        if i == len(self._keys) or self._keys[i] != r:
            return r
        value = struct.unpack_from("<I", self._forms, 8 + 8 * i)[0]
        if value == COMPACT_SENTINEL:
            return None
        if value < NEG:
            return value
        start = self._offset + (value & 0x7FFFFFFF)
        if start + 4 > len(self._forms):
            raise ValueError("truncated formas.bin payload header")
        size = struct.unpack_from("<I", self._forms, start)[0]
        end = start + 4 + size
        if size < 8 or end > len(self._forms):
            raise ValueError("truncated or invalid formas.bin payload body")
        return int.from_bytes(self._forms[start + 4 : end], "little")

    def equivalent(self, left: int, right: int) -> bool | None:
        """Return True (equivalent), False (separated), or None (undecided)."""
        return _compare(self[left], self[right], self.limit, self)

    def words(self, start: int, count: int) -> array:
        """Copy raw LE u32 words for `[start, start + count)` (bit 31 = negative)."""
        s = _nonneg_int(start, "start")
        c = _nonneg_int(count, "count")
        end = s + c
        if end > self.limit:
            raise IndexError(end)
        data = self._require_open()
        result = array("I")
        with memoryview(data) as view:
            result.frombytes(view[4 * s : 4 * end])
        if sys.byteorder == "big":
            result.byteswap()
        if self._aliases:
            for i, word in enumerate(result):
                if word >> 31:
                    r = word & 0x7FFFFFFF
                    result[i] = NEG | self._aliases.get(r, r)
        return result

    def close(self) -> None:
        if self._data is not None and not self._data.closed:
            self._data.close()
        self._data = None

    def __enter__(self) -> ClassIndex:
        return self

    def __exit__(self, *exc: object) -> None:
        self.close()
