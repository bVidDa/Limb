# Frontier Snapshot: `BLC 44–46` & `[0, 1B)` (`Limb-TILC v1.2.2`)

This document freezes the exact frontier reached at the end of the `Limb-TILC` `v1.2.x` campaign so external researchers and AI agents can verify every closed bound and resume directly from the **`95` unique open terms** catalogued in [`data/frontiers/open_95_catalogue.csv`](../data/frontiers/open_95_catalogue.csv).

---

## 1. Exact Frontier Summary (100% Live `limb_verify.exe` Audited)

| Domain | Total / Input | Closed | Open | Coverage | Artifact |
|---|---:|---:|---:|---:|---|
| **`BLC 4..=43`** | `1,819,529,156` | `1,819,529,156` | **`0`** | `100 %` | [`docs/BLC43.md`](BLC43.md) |
| **`BLC 44`** | `1,573,331,752` | `1,573,331,751` | **`1`** | `99.99999994 %` | [`data/frontiers/blc44_open.txt`](../data/frontiers/blc44_open.txt) (`273275001`) |
| **`BLC 45`** (from `61` holdouts) | `61` | `47` | **`14`** | `77.05 %` | [`data/frontiers/blc45_open.txt`](../data/frontiers/blc45_open.txt) |
| **`BLC 46`** (from `162` holdouts) | `162` | `132` | **`30`** | `81.48 %` | [`data/frontiers/blc46_open.txt`](../data/frontiers/blc46_open.txt) |
| **`[0, 100M)` / `[0, 200M)`** | `200,000,000` | `200,000,000` | **`0`** | `100 %` | — |
| **`[0, 500M)`** | `500,000,000` | `499,999,978` | **`22`** | `99.9999956 %` | subset of `lid_1b_open.txt` |
| **`[0, 1B)`** (from `197` holdouts) | `197` | `134` | **`63`** | `99.9999937 %` | [`data/frontiers/lid_1b_open.txt`](../data/frontiers/lid_1b_open.txt) |
| **Deduplicated union** | — | — | **`95`** | — | [`data/frontiers/open_95_catalogue.csv`](../data/frontiers/open_95_catalogue.csv) |

Overlap breakdown (verified directly against `limb codec`):
- `BLC 44 ∩ [0, 1B)` = `1` (`LID 273275001`, 44-bit BLC `01000110100001100110000111000000111100111010`)
- `BLC 45 ∩ [0, 1B)` = `6`
- `BLC 46 ∩ [0, 1B)` = `6`
- `1 + 14 + 30 + 63 - 1 - 6 - 6 = 95` unique open terms.

Every term in `data/frontiers/open_95_catalogue.csv` carries `lid`, `blc_bits`, `blc`, membership flags (`in_blc44`, `in_blc45`, `in_blc46`, `in_1b`), and exact de Bruijn syntax.

---

## 2. Certified Proof Base (`81 / 81` Lean 4.37.0 Modules, `40` BLC Tags)

All `81` modules (`16` root + `65` `Theory/*`) and `382` theorems pass `scripts/audit_all_lean.ps1` with `0` warnings, `0` `sorry`, zero Mathlib, and standard axioms `[propext, Classical.choice, Quot.sound]` only.

| Family | Wire Tag(s) | Role in Frontier Closure |
|---|---|---|
| Core normalizers & demand | `BN`, `BDem`, `BDN` | Strong normal-order, eager demand, and hash-consed DAG NF witnesses |
| Affine / `K`-algebra normalizers | `BKAlg`, `BEndo` | `K^n` affine DAG normalizers (`558284841`) & `EndoClasses` v4 (`3703063497`, `3703063689`) |
| Preorder traps & Böhm/pair loops | `BPT`, `BBL`, `BIx` | Full-$\beta$ $\lambda I$/$\lambda K$ traps, multi-hole Böhm loops, indexed marks |
| Inductive counters & peels | `BCL`, `BKP`, `BKS`, `BAR`, `BPDS`, `BKC`, `BLIP`, `BEta` | Counter loops (`S1–S4E`), Krivine parameter/step loops, PDS trie closure, parity/nesting $\lambda I$ peels, $\eta$-postponement |
| Typed & combinator witnesses | `BSF`, `BT`, `BE`, `BW`, `BLI`, `BCTL`, `BRy` | System $F_\omega$ Girard–Tait `CR`, `BLC 4..=43` exhaustive closure |

---

## 3. Reproducible Verification & Resumption Commands

```powershell
# Re-run proving over the 44/45/46-bit open sets (expects 1 / 14 / 30 open unless new rules are added)
.\target\release\limb.exe prove --blc-file data\frontiers\blc44_open.txt --deep --certs target\f44.certs
.\target\release\limb.exe prove --blc-file data\frontiers\blc45_open.txt --deep --certs target\f45.certs
.\target\release\limb.exe prove --blc-file data\frontiers\blc46_open.txt --deep --certs target\f46.certs

# Re-run the fused Stage 6d/6e closer on the 63 open [0, 1B) LIDs
.\target\release\limb.exe close data\frontiers\lid_1b_open.txt --out-dir target\close_1b

# Verify any emitted certificate stream live with the Lean 4.37.0 kernel verifier
.\target\lean\limb_verify.exe blc --jobs 8 target\f46.certs
```

---

## 4. Open Directions for Handoff

1. **Sole `BLC 44` holdout (`LID 273275001`):** See [`docs/HOLDOUT_44.md`](HOLDOUT_44.md) for the Rounds 12–16 Lean implication ladder (`NF(M) ⇒ NF(121) ⇒ NF(159) ⇒ NF(125)`), the verified GAL cliff between `125.blc` (`NORM`) and `159.blc` (`LIMIT 500M`), and the unconditional `Bridge16.innerNF` equivalence. Key open targets: `NF(r (G X))` vs `NF(A_0)`, `G (G t_0)`, `probe(key)`, and unrestricted `Mergeable`.
2. **Deep `BLC 45/46` & `[500M, 1B)` holdouts:** Generalizing `KrivinePds` / `KrivineParamSteps` to multi-parameter growing-arity invariants and certifying a duplicating complete-development (`dev1`/`dev2`) grammar in `OmegaDivVerify.lean` (see [`docs/DEAD_ENDS.md`](DEAD_ENDS.md#1-pushing-chaitins-ω_λ-upper-bound-below-1291024-via-static-trapsafe--affine-grammars-r_v8-or-4345-bit-census)).
3. **Standalone verification hygiene:** Every theorem family must preserve zero-float pure-$\beta$ semantics (no $\eta$ in `eval`/`normalize`/`golf`), `< 1,000` physical LOC per file, and the `5`-dep core workspace boundary (`Cargo.lock == 18`).
