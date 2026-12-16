# limb (`v0.9.0`)

`limb` is a clean, high-performance untyped λ-calculus engine built around an acyclic 6-crate `wasm32`-clean Rust workspace, a zero-Mathlib Lean 4.37.0 formal trust kernel + engine-theory suite (37 files, 219 audited theorems), an independent Python reference oracle, an opt-in standalone `Blind` acceleration bridge (`crates/limb-blind`), and a frozen Layer-3 SDK (`limb-py` + `limb rpc` NDJSON + `limb-counter-ir-1`):

- **Bijective λ-term enumeration, `.lam` frontend, pure-β prelude, DAG unfolding & Tromp diagrams (`limb-codec`):** exact `nuevo-lambda` `N <-> Λ` (`u64` / `BigUint` / `encode_bounded`), signed zigzag `Z <-> Λ`, preorder compressed tape, iterative stack-safe **`dag_to_nodes`**, indexed β-edges, first-class **BLC**, classic λ-notation parser (`\x y. e`, `λx. e`, Tromp 1-based De Bruijn, `let`/`fix`), **pure-β functional prelude** (`PRELUDE_LAM` 30 combinators with unreachable-binding pruning + exact `BigUint` Church/Bool/Pair/List/BinNat codecs), and **Tromp `boxchar` Unicode/ASCII diagrams**.
- **Exact affine β-compilation (`limb-arith`):** compiles leftmost-outermost β-reductions into disjoint modular progressions `a + bq -> c + eq` (2,705-rule catalog with exact compressed paths covering 41.35 % of closed ranks in O(1)) and verifies multi-step Diophantine joins without sampling.
- **Strong normal-order β-evaluators (`limb-eval`):** four cooperating engines (`Machine` incl. zero-alloc `run_blc_width`, `Need`, `Dag` incl. saturating `Graph::run_proof` for astronomical DAGs & `normalize_dag_tree`, symbolic `Grammar` with pure-β `Const`/`Wrap`/`Dead`/`NeutralWrap` peeling, **`SelfIter`** pure-β Church-preserving self-iterators (`symbol.rs`, `self_iter.rs`) with total-order `SizeRank`, direct `&[Node]` `symbolic_tree`/`normalize_compact_tree`, and exact `blc_bits` DP), direct BLC/tree normalization (**`14.51 ms` min / `14.95 ms` median** on 1,197 `strong-reduction-tests` cases, **9.3× faster than `blam`**, **5.0× faster than `tromp/AIT`**), and persistent-seed `ScanSeed` + scan-time negative-link short-circuit `batch`.
- **1B-scale streaming prover, arbitrary-term proving (`TreeProver`), `0`-open `[0, 100M)` & `2`-open `[0, 200M)` closure, Counter-IR & Lean 4.37.0 kernel (`limb-prove` + `lean/`):**
  - **2.89× faster 1B Rust prover:** flat CSR `FastTable` + 4-byte `Op(u32)` + fused single-pass `Queue` + persistent `ScanSeed` certifies **`[0, 100M)`** in **`11.89 s` Rust + `3.77 s` parallel Lean = `15.67 s` total** (`0.506 s` on `[0, 10M)`).
  - **Arbitrary-term engine (`prove_tree` + warm `TreeProver` + `limb eval/prove --lam|--blc` + 14-tag `BlcVerify.lean`):** zero `u64` LID ceiling; evaluates and Lean-certifies arbitrary-bit programs across `BN`, `T`+`B`, `BH`/`BR`, `BP`, `BA`, `BS`, `BU`, `BNR`, `BI`, `BInd`, `BC`, `BIx`, and **`BT2`** (`Towers2`).
  - **First Billion `[0, 1,000,000,000)` frontier under `200` open (zero per-LID hacks):** 461 curated + 2,000 Tier-3 safe tables + `wide_table_search` + 3-tier CDCL SAT (`cdcl.rs` + `synth_safe.rs` incl. `Style::Absorb` + `Intersections.lean`) + demand-guided `Patterns.lean` + `Rates.lean` + `Unitaries.lean` + multi-hole `Schemes.lean` + `Memory.lean` + `IndSchemes.lean` + `CounterMarks.lean` + CDCL SAT `Tag P` (`counter_marks_synth/`) + **`IndexedMarks.lean` (`indexed_marks.rs` + `u128` `gfp` + `peel_gfp` + `K2_CPS_R` + 2-var CDCL SAT `Tag I` `sat/`)** + **`Towers2.lean` (`towers2.rs`: `MaxDrop` `Tag M`, `Flip-GR2` `Tag F`, `CFMark` `Tag C`)** + **`EagerSmartDemand` (`demand_pos.rs`)** achieved **`0` open in `[0, 100M)` (`100.0000000 %`)**, **`2` open in `[0, 200M)` (`99.9999990 %`, `-89.5 %`)**, **`66` open in `[0, 500M)` (`99.9999868 %`)**, and **`197` open across all `[0, 1B)` (`99.9999803 %` closed — `191.5×` fewer open than `NuevoLambda` rev6)** (all `202 / 202` new `v0.8.0` Lean divergence certificates verified live in Lean 4).
  - **Empirical Counter-IR extractor (`counter_ir.rs` + `limb extract-ir`):** strong normal-order head-event tracer + exact `i128` polynomial & fraction-free Bareiss coupled-affine matrix lifter (`limb-counter-ir-1`, `"proof_status": "empirical_fit"`).
  - **100 % Lean 4.37.0 audit (`scripts/audit_all_lean.ps1`):** **21-module `limb_verify.exe`** (`14` streaming modes) + **37 / 37 `.lean` files** (`14` root kernel incl. 4-module **`OmegaVerify`** + `23` `lean/Theory/*` incl. **`SelfIter.lean`**, **`IndexedMarks.lean`**, **`Towers2.lean`**) + **219 / 219 theorems** (`106` root + `113` theory) audited in `34.82 s` with `0` warnings, `0 sorry`, strictly `[propext, Classical.choice, Quot.sound]`.
- **Native BLC exhaustive census & AIT (`limb-ait` + `lean/OmegaVerify.lean` + `lean/Theory/SelfIter.lean`):**
  - **`0`-open `BLC 4..=41` (`526,039,969` closed terms) & `0`-open `BLC 4..=42` (`978,614,437` closed terms):** **`100.0000000 %` closed (`0` open)** across ALL **`978,614,437`** closed BLC programs of length `4..=42` bits (`975,085,570` normal + `3,528,867` divergent) in `220.4 s`, with **all `3,528,867 / 3,528,867` `BlcVerify.lean` certificates verified live in Lean 4.36.0**! Closes **`BBλ(40) > 2^^^17`**, **`BBλ(41) > 2^(2^134)`** (`N(3^(3^85))`), and **`BBλ(42) > 2^^^17`** (`L(1, F F F)`).
  - **Exact zero-float `Q0.128` Chaitin's $\Omega_\lambda$ (`omega_norm` v3 + `R_v7` + 4-module `OmegaVerify`):** certifies **`[0.12573846597, 0.12597943533]`** at `max_bits=42` (`census_open = 0`, width **`0.000240969`**, **12.9 % tighter than `v0.7.0`**), crossing the **12-bit** dyadic lower bound (`Ω_λ > 515 / 4096 = 0.001000000011_2`, and **19-bit** `65923 / 524288`, kernel-proved in `OmegaVerify.lean` across `52` `OmegaVerify`-suite theorems), plus exact Solomonoff $m(x)$ / $K(x)$ / Levin speed prior.
- **Inverse indexing, `NL-classes-1`, bridges & certified pure-β golf (`limb-index`):** `InverseIndex`, 128-bit DP `best_expansion`, `synthesis::search`, `NL-classes-1`, `OMIT` `OpenForest`, `bridges`, and certified pure-β **`limb golf`** (`0` η-moves, `Links.lean` proofs, `GolfResult::link_steps`).
- **Opt-in standalone `Blind` bridge (`crates/limb-blind`):** excluded `wasm32`-clean zero-float crate accelerating canonical compiled `Blind` PIDs & `peid-to-lid` Church CPS terms via `BlindSession` with **bit-for-bit pure-β parity** against `limb-eval` (up to **`30.6×`** on `$fib` and **`172.4×`** on `$counter(T=500)`), keeping root `Cargo.lock` untouched (exact 5 direct external core deps).
- **Complete Layer-3 SDK (`limb-py v0.9.0`, `limb rpc`, CLI `--json`):** **68 native PyO3 symbols** in `limb._native`, warm persistent NDJSON **`limb rpc`** (`limb-rpc-1`, backed by `TreeProver`, `< 0.1 ms` per call, zero external JSON deps), `--json`/`--prelude` CLI flags, and deterministic differential fuzzers (**`218` workspace + `5` `limb-blind` = `223` Rust tests** + **`35` Python tests**; **`116 / 116`** `Plim v0.3.0` cross-repo tests passing).

## Documentation (AI-Native)

- [`AGENTS.md`](AGENTS.md) — sacred invariants, `< 1000` physical LOC governance, and agent workflow.
- [`CHANGELOG.md`](CHANGELOG.md) — release history through `v0.9.0`.
- [`docs/DEAD_ENDS.md`](docs/DEAD_ENDS.md) — verified dead ends & walls (`Ω_λ` `129/1024`, root-workspace optional `blind-*`).
- [`docs/HANDOFF.md`](docs/HANDOFF.md) — freeze & handoff manual for future Layer-3 agents bridging `Blind`, `Plim`, and `limb`.
- [`docs/BRIDGE_CONTRACT.md`](docs/BRIDGE_CONTRACT.md) — versioned `limb-rpc-1`, `limb-py`, Rust Layer-3 APIs, `limb-blind`, prelude, and Lean verification contract.
- [`docs/FORMAT.md`](docs/FORMAT.md) — exact `nuevo-lambda` bijection, Elias-gamma, and BLC specification.
- [`docs/SEMANTICS.md`](docs/SEMANTICS.md) — strong normal-order β-reduction without η and step accounting.
- [`docs/ARCHITECTURE.md`](docs/ARCHITECTURE.md) — acyclic 6-crate graph, 37-file Lean layout, and module map.
- [`docs/BENCHMARKS.md`](docs/BENCHMARKS.md) — locally measured `v0.9.0` benchmark results, `limb-blind` speedups, and baselines.
- [`docs/adr/0001-workspace-architecture.md`](docs/adr/0001-workspace-architecture.md) — workspace & direct-BLC ADR.

## Quick Start

```powershell
# 1. Full quality gate: Python oracle + 35 Python/fuzz tests, fmt, clippy -D warnings,
#    6-crate (+ conditional limb-blind) wasm32, 223 Rust release/fuzz/parity tests, < 1000 LOC cap
$env:RUSTC_WRAPPER = ''
powershell -NoProfile -ExecutionPolicy Bypass -File scripts\fast_check.ps1

# 2. Full 100% Lean 4.37.0 audit (37/37 files, 219/219 theorems, 0 warnings) + native verifier
powershell -NoProfile -ExecutionPolicy Bypass -File scripts\verify_lean.ps1 -Theory
powershell -NoProfile -ExecutionPolicy Bypass -File scripts\audit_all_lean.ps1

# 3. Release CLI: census, arbitrary-term proving, AIT (0-open BLC 4..42 & Omega 42b), golf, Counter-IR, RPC
cargo build --release -p limb-cli
.\target\release\limb.exe eval --lam "pow (succ (succ zero)) (succ (succ (succ zero)))" --prelude --json
.\target\release\limb.exe prove --lam "(\x. x x) (\x. x x)" --cert target\omega.blc
.\target\release\limb.exe ait census 4 42 --certs target\blc42.certs
.\target\release\limb.exe ait omega --max-bits 42
.\target\release\limb.exe golf --lid 11022 --metric lid --synth-stop 7000
.\target\release\limb.exe extract-ir --lid 219085353 --events 32768
'{"id":1,"method":"ping"}' | .\target\release\limb.exe rpc

# 4. Build optional 68-symbol PyO3 native extension (`limb._native`) and run all Python suites
python scripts\build_py.py
$env:PYTHONPATH = "$PWD\python"; python -m unittest discover -s tests -v
```
