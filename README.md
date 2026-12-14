# limb (`v0.6.0`)

`limb` is a clean, high-performance untyped λ-calculus engine built around an acyclic 6-crate `wasm32`-clean Rust workspace, a zero-Mathlib Lean 4.36.0 formal trust kernel + engine-theory suite (31 files, 137 audited theorems), an independent Python reference oracle, and a frozen Layer-3 SDK (`limb-py` + `limb rpc` NDJSON + `limb-counter-ir-1`):

- **Bijective λ-term enumeration, `.lam` frontend, pure-β prelude & Tromp diagrams (`limb-codec`):** exact `nuevo-lambda` `N <-> Λ` (`u64` / `BigUint` / `encode_bounded`), signed zigzag `Z <-> Λ`, preorder compressed tape, indexed β-edges, first-class **BLC**, classic λ-notation parser (`\x y. e`, `λx. e`, Tromp 1-based De Bruijn, `let`/`fix`), **pure-β functional prelude** (`PRELUDE_LAM` 30 combinators with unreachable-binding pruning + exact `BigUint` Church/Bool/Pair/List/BinNat codecs), and **Tromp `boxchar` Unicode/ASCII diagrams**.
- **Exact affine β-compilation (`limb-arith`):** compiles leftmost-outermost β-reductions into disjoint modular progressions `a + bq -> c + eq` (2,705-rule catalog with exact compressed paths covering 41.35 % of closed ranks in O(1)) and verifies multi-step Diophantine joins without sampling.
- **Strong normal-order β-evaluators (`limb-eval`):** four cooperating engines (`Machine` incl. zero-alloc `run_blc_width`, `Need`, `Dag` incl. `normalize_dag_tree`, symbolic `Grammar` with pure-β `Const`/`Wrap`/`Dead` peeling, direct `&[Node]` `symbolic_tree`/`normalize_compact_tree`, and exact `blc_bits` DP), direct BLC/tree normalization (**`14.51 ms` min / `14.95 ms` median** on 1,197 `strong-reduction-tests` cases, **9.3× faster than `blam`**, **5.0× faster than `tromp/AIT`**), and persistent-seed `ScanSeed` + scan-time negative-link short-circuit `batch`.
- **1B-scale streaming prover, arbitrary-term proving, frontier closure, Counter-IR & Lean 4.36.0 kernel (`limb-prove` + `lean/`):**
  - **2.89× faster 1B Rust prover:** flat CSR `FastTable` + 4-byte `Op(u32)` + fused single-pass `Queue` + persistent `ScanSeed` certifies **`[0, 100M)`** in **`11.89 s` Rust + `3.77 s` parallel Lean = `15.67 s` total** (`0.506 s` on `[0, 10M)`).
  - **Arbitrary-term engine (`prove_tree` + `limb eval/prove --lam|--blc` + 12-tag `BlcVerify.lean`):** zero `u64` LID ceiling; evaluates and Lean-certifies arbitrary-bit programs across `BN`, `T`+`B`, `BH`/`BR`, `BP`, `BA`, `BS`, `BU`, `BNR`, `BI`, `BInd`, `BC`.
  - **First Billion `[0, 1,000,000,000)` live frontier (zero per-LID hacks):** 461 curated + 2,000 Tier-3 safe tables + `wide_table_search` + 3-tier CDCL SAT (`cdcl.rs` + `synth_safe.rs` + `Intersections.lean`) + `Patterns.lean` + `Rates.lean` + `Unitaries.lean` + multi-hole `Schemes.lean` + `Memory.lean` + **`CounterMarks.lean`** (`Tag G` rate-guards & `Tag P` pushdown/max-depth automata) + **`IndSchemes.lean`** (`IH`/`IR` inductive parametric schemes) + `demand_pos.rs` reduced open cases to **`712` across `[0, 1B)` (`99.9999288 %` closed — 53.0× fewer open than `NuevoLambda` rev6)**, with **`[0, 100M)` down to `4` open**, **`[0, 200M)` at `43` open**, and **`[0, 500M)` at `261` open** (all `244 / 244` new `v0.6.0` divergence certificates verified live in Lean 4.36.0 in `< 0.30 s`).
  - **Empirical Counter-IR extractor (`counter_ir.rs` + `limb extract-ir`):** strong normal-order head-event tracer + exact `i128` polynomial & fraction-free Bareiss coupled-affine matrix lifter (`limb-counter-ir-1`, `"proof_status": "empirical_fit"`).
  - **100 % Lean 4.36.0 audit (`scripts/audit_all_lean.ps1`):** **20-module `limb_verify.exe`** (`12` streaming modes) + **31 / 31 `.lean` files** (`11` root kernel incl. **`OmegaVerify.lean`** + `20` `lean/Theory/*`) + **137 / 137 theorems** (`61` root + `76` theory) audited with `0` warnings, `0 sorry`, strictly `[propext, Classical.choice, Quot.sound]`.
- **Native BLC exhaustive census & AIT (`limb-ait` + `lean/OmegaVerify.lean`):**
  - **`0`-open `BLC 4..=39` (`152,937,208` closed terms):** **`17.40 s`** with **`0` open** (`152,443,013` normal + `494,195` divergent), **all `494,195` `BlcVerify.lean` certs verified live in Lean 4.36.0 in `2.256 s`**; `BBλ(39) = N(3^7625597484987)` (`> 2^7625597484990` bits) and `BBλ(40) = N(2^(2^2059))` computed symbolically inline.
  - **`BLC 4..=40..42`:** **`3` open** in `4..=40` (`283.8M` terms, `79.0 s`), **`9` open** in `4..=41` (`526.0M` terms, `115.6 s` — **20× fewer open than `a9lim/blam`**), and **`29` open** in `4..=42` (**`978,614,437` closed terms**, `99.9999970 %` closed, `224.09 s`).
  - **Exact zero-float `Q0.128` Chaitin's $\Omega_\lambda$ + `OmegaVerify.lean`:** certifies **`[0.12558019402, 0.12598237516]`** at `max_bits=41` (`[0.12556618456, 0.12598257129]` at `max_bits=40`, beating `a9lim/blam`'s 41-bit bound on both sides even at 35 bits!), backed by kernel-proved `OmegaVerify.lean` theorems (`12` theorems, zero floats, zero Mathlib), plus exact Solomonoff $m(x)$ / $K(x)$ / Levin speed prior.
- **Inverse indexing, `NL-classes-1`, bridges & certified pure-β golf (`limb-index`):** `InverseIndex`, 128-bit DP `best_expansion`, `synthesis::search`, `NL-classes-1`, `OMIT` `OpenForest`, `bridges`, and certified pure-β **`limb golf`** (`0` η-moves, `Links.lean` proofs).
- **Complete Layer-3 SDK (`limb-py v0.6.0`, `limb rpc`, CLI `--json`):** **68 native PyO3 symbols** in `limb._native`, warm persistent NDJSON **`limb rpc`** (`limb-rpc-1`, `< 0.1 ms` per call, zero external JSON deps), `--json`/`--prelude` CLI flags, and deterministic differential fuzzers (`177` Rust tests + `35` Python tests).

## Documentation (AI-Native)

- [`AGENTS.md`](AGENTS.md) — sacred invariants, `< 1000` physical LOC governance, and agent workflow.
- [`docs/HANDOFF.md`](docs/HANDOFF.md) — freeze & handoff manual for future Layer-3 agents bridging `Blind` + `limb`.
- [`docs/BRIDGE_CONTRACT.md`](docs/BRIDGE_CONTRACT.md) — versioned `limb-rpc-1`, `limb-py`, prelude, and Lean verification contract.
- [`docs/FORMAT.md`](docs/FORMAT.md) — exact `nuevo-lambda` bijection, Elias-gamma, and BLC specification.
- [`docs/SEMANTICS.md`](docs/SEMANTICS.md) — strong normal-order β-reduction without η and step accounting.
- [`docs/ARCHITECTURE.md`](docs/ARCHITECTURE.md) — acyclic 6-crate graph, 31-file Lean layout, and module map.
- [`docs/BENCHMARKS.md`](docs/BENCHMARKS.md) — locally measured `v0.6.0` benchmark results and baselines.
- [`docs/adr/0001-workspace-architecture.md`](docs/adr/0001-workspace-architecture.md) — workspace & direct-BLC ADR.

## Quick Start

```powershell
# 1. Full quality gate: Python oracle + 35 Python/fuzz tests, fmt, clippy -D warnings,
#    6-crate wasm32, 177 Rust release/fuzz tests, < 1000 physical LOC cap
$env:RUSTC_WRAPPER = ''
powershell -NoProfile -ExecutionPolicy Bypass -File scripts\fast_check.ps1

# 2. Full 100% Lean 4.36.0 audit (31/31 files, 137/137 theorems, 0 warnings) + native verifier
powershell -NoProfile -ExecutionPolicy Bypass -File scripts\verify_lean.ps1 -Theory
powershell -NoProfile -ExecutionPolicy Bypass -File scripts\audit_all_lean.ps1

# 3. Release CLI: census, arbitrary-term proving, AIT (0-open BLC 4..39 & Omega), golf, Counter-IR, RPC
cargo build --release -p limb-cli
.\target\release\limb.exe eval --lam "pow (succ (succ zero)) (succ (succ (succ zero)))" --prelude --json
.\target\release\limb.exe prove --lam "(\x. x x) (\x. x x)" --cert target\omega.blc
.\target\release\limb.exe ait census 4 39 --certs target\blc39.certs
.\target\release\limb.exe ait omega --max-bits 40
.\target\release\limb.exe golf --lid 11022 --metric lid --synth-stop 7000
.\target\release\limb.exe extract-ir --lid 219085353 --events 32768
'{"id":1,"method":"ping"}' | .\target\release\limb.exe rpc

# 4. Build optional 68-symbol PyO3 native extension (`limb._native`) and run all Python suites
python scripts\build_py.py
$env:PYTHONPATH = "$PWD\python"; python -m unittest discover -s tests -v
```
