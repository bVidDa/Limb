# limb (`v0.4.0`)

`limb` is a clean, high-performance untyped λ-calculus engine built around an acyclic 6-crate `wasm32`-clean Rust workspace, a zero-Mathlib Lean 4.36.0 formal trust kernel + engine-theory suite, and an independent Python reference oracle:

- **Bijective λ-term enumeration, `.lam` frontend & Tromp diagrams (`limb-codec`):** exact `nuevo-lambda` `N <-> Λ` (`u64` / `BigUint` / 2-level block division / partial root contraction), signed zigzag `Z <-> Λ`, preorder compressed tape, indexed β-edges, first-class **BLC**, classic λ-notation parser (`\x y. e`, `λx. e`, Tromp 1-based De Bruijn, `let`/`fix`, top-level `.lam` files), and **Tromp `boxchar` Unicode/ASCII lambda diagrams**.
- **Exact affine β-compilation (`limb-arith`):** compiles leftmost-outermost β-reductions into disjoint modular progressions `a + bq -> c + eq` (2,705-rule catalog covering 41.3 % of closed ranks in 1 step) and verifies multi-step Diophantine joins without sampling.
- **Strong normal-order β-evaluators (`limb-eval`):** four cooperating engines (`Machine`, `Need`, `Dag`, symbolic `Grammar` with direct `&[Node]` `symbolic_tree`/`normalize_compact_tree` and exact `blc_bits` DP), direct BLC/tree normalization (**`14.51 ms` min / `14.95 ms` median** on 1,197 `strong-reduction-tests` cases, `271,895,000,490,864,801` logical contractions), and `98.37 M LID/s` parallel range census (`batch`).
- **1B-scale streaming divergence prover, automated open-case closure & Lean 4.36.0 trust kernel (`limb-prove` + `lean/`):**
  - 461 immutable `Trap.Safe` curated tables + **2,000 hit-ranked Tier-3 extended safe tables**, zero-allocation flat-preorder `Scratch` (`find_nodes`, `find_deep`), Rayon two-tier `Queue` with `TriSigns`, streaming resumable `--dir`/`--resume` census, `H`/`R` routes, **DAG pattern recurrence (`patterns.rs` + `Patterns.lean`)**, **affine rate-wrapper marking (`rates.rs` + `Rates.lean`)**, multi-phase `schemes`, WHNF `memory`, and unified 4-stage automated closure cascade `limb close` / `limb prove --close-open`.
  - **15-module `limb_verify.exe`** (`certs`, `links`, `routes`, `blc`, `schemes`, `memory`, `patterns`, `rates`) with Tier-1 zero-alloc `fastCheck` + closed-subterm `closedReader` in `Verify.lean` and inline compiled C# streaming chunker in `scripts/verify_lean_parallel.ps1`: re-verifies **all `11,284,254` `C` certs of `[0, 1B)`** (including formerly hanging depth-25 table-231 cases) in **`13.71 s`** (**27.5× faster** than `v0.3.0`'s `377.2 s + 3 hangs`), plus **16 formal Lean 4 theory modules** (`lean/Theory/`, 65 theorems axiom-audited, `0 sorry`).
  - **First Billion `[0, 1,000,000,000)` live result:** automated closure reduced open cases from `18,175` to **`2,186`** (**`99.99978 %`** closed; `[0, 100M)` = `22` open, `[0, 500M)` = `807` open, `[500M, 1000M)` = `1,379` open — **17.2× fewer open** than `NuevoLambda` rev6's `37,722`), with all `15,927` new divergence proofs kernel-verified in Lean 4.36.0 in `23.17 s` (zero per-LID hacks).
- **Native BLC exhaustive census & Algorithmic Information Theory (`limb-ait` + `lean/BlcVerify.lean`):** zero-alloc `[Node; 64]` closed-BLC enumerator with O(1) `has_redex` bypass, `4..=32`-bit exhaustive census in **`106 ms`** (`0` open, **4.2× faster than `blam`**), `4..=35`-bit census + exact `BBλ(35) = 5·3²⁷ + 6 = 38,127,987,424,941` bits resolved inline without unfolding in **`555 ms`**, zero-float exact $2^{-128}$ **Chaitin's $\Omega$** certifying **9 leading binary digits (`0.001000000`)** in `110 ms`, exact Solomonoff $m(x)$ / $K(x)$ / Levin speed prior, and `BlcVerify.lean` streaming BLC divergence auditor.
- **Inverse β-indexing, synthesis, `NL-classes-1`, bridges & certified pure-β golf (`limb-index`):** exhaustive `InverseIndex`, 128-bit DP `best_expansion`, `synthesis::search`, byte-compatible `NL-classes-1`, `OMIT` `OpenForest`, multi-step `bridges`, and **certified pure-β compressor `limb golf`** (0 η-moves, forward/BFS + DP expansion + `let`-sharing + `--au` + meet-in-the-middle, emitting `Links.lean` certificates).
- **Unified CLI, `limb-py`, `limb.expr` & optional SAT tool (`limb-cli`, `limb-py`, `python/limb`, `tools/`):** `limb` CLI (`eval`, `codec`, `golf`, `census`, `prove`, `close`, `ait`, `classes`, `index`, `bench`), 36-symbol PyO3 extension `limb._native`, pure-Python DSL `limb.expr`, and optional SAT table synthesizer `tools/synth_tables.py`.

## Documentation (AI-Native)

- [`AGENTS.md`](AGENTS.md) — sacred invariants, `< 1000 LOC` governance, and agent workflow.
- [`docs/FORMAT.md`](docs/FORMAT.md) — exact `nuevo-lambda` bijection, Elias-gamma, and BLC specification.
- [`docs/SEMANTICS.md`](docs/SEMANTICS.md) — strong normal-order β-reduction without η and step accounting.
- [`docs/ARCHITECTURE.md`](docs/ARCHITECTURE.md) — acyclic 6-crate graph, Lean 4 kernel/theory layout, and module map.
- [`docs/BENCHMARKS.md`](docs/BENCHMARKS.md) — locally measured `v0.4.0` benchmark results and baselines.
- [`docs/adr/0001-workspace-architecture.md`](docs/adr/0001-workspace-architecture.md) — workspace & direct-BLC ADR.

## Quick Start

```powershell
# 1. Full Rust + 6-crate wasm32 + Python oracle + differential + API + expr + classes + SAT tests
powershell -ExecutionPolicy Bypass -File scripts/fast_check.ps1

# 2. Compile 15-module Lean 4.36.0 verifier + audit all 16 theory modules (65 theorems)
powershell -ExecutionPolicy Bypass -File scripts/verify_lean.ps1 -Theory

# 3. Build release CLI and run streaming census, open-case closure, AIT, or certified golf
cargo build --release -p limb-cli
.\target\release\limb.exe prove --census 10000000 --dir target\census_10m
.\target\release\limb.exe close target\census_10m\open.txt --out-dir target\census_10m\closed
.\target\release\limb.exe ait bb 4 35
.\target\release\limb.exe ait omega --max-bits 32
.\target\release\limb.exe codec --from-lam "\f x. f (f x)" --to-blc --diagram unicode
.\target\release\limb.exe golf --lid 11022 --metric lid --synth-stop 7000

# 4. Build optional PyO3 native extension (`limb._native`) and run all Python suites
python scripts/build_py.py
$env:PYTHONPATH = "$PWD\python"; python -m unittest discover -s tests -v
```
