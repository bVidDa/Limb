# Architecture Overview (`v0.5.0`)

`limb` is organized as a strictly **acyclic** 6-crate pure-core Rust workspace plus `limb-cli` (incl. `limb rpc` NDJSON server and `limb extract-ir`), an optional 68-symbol PyO3 extension (`limb-py`), an independent Python reference oracle (`python/limb/oracle.py`), pure-Python algebraic DSL (`python/limb/expr.py`), stdlib `mmap` class reader (`python/limb/classes.py`), optional standalone SAT table synthesizer (`tools/synth_tables.py`), and a self-contained 28-file Lean 4.36.0 formal verification kernel + engine-theory suite (`lean/`).

## 1. Crate Dependency Graph

```text
          limb-codec   (LID u64/BigUint/encode_bounded, Node tape, BLC, .lam frontend, pure-β prelude, boxchar, β edges)
              │
              ▼
          limb-arith   (Affine rules a+bq -> c+eq, 2705-rule catalog + exact paths, shortcut_with_path, Compiler)
              │
              ▼
          limb-eval    (Machine, Need, Dag + normalize_dag_tree, Grammar + blc_bits, ScanSeed/neg-filter batch)
              │
              ▼
          limb-prove   (CSR FastTable, 461+2000 tables, TriSigns, fused Queue, Routes, Patterns, Rates, Unitaries,
                        CDCL synth_safe, demand_pos, Schemes, Memory, prove_tree, counter_ir)
          (+ lean/)    (17-module limb_verify.exe [10 modes] + 28/28 Lean files / 114/114 audited theorems)
             / \
            ▼   ▼
   limb-index   limb-ait   (6th wasm32-clean core crate: 0-open BLC 4..35, BBλ(35), Q0.128 Chaitin Ω, Solomonoff/Levin)
   (InverseIndex, DP extract, synthesis, NL-classes-1, OMIT OpenForest, bridges, certified pure-β golf)
            \   /
             ▼ ▼
          limb-cli     |   limb-py (excluded from default workspace; optional PyO3 0.23.5 cdylib, 68 symbols)
```

### Design Rules
- **Pure core crates** (`limb-codec`, `limb-arith`, `limb-eval`, `limb-prove`, `limb-index`, `limb-ait`) keep OS/filesystem/Rayon paths gated under `#[cfg(not(target_arch = "wasm32"))]` and **all 6 compile cleanly on `wasm32-unknown-unknown`** with zero warnings.
- **Zero `u64` ceiling on `&[Node]` paths:** External λ-terms and BLC programs enter `limb-eval` (`normalize_tree`, `normalize_dag_tree`, `symbolic_tree`, `normalize_compact_tree`), `limb-prove` (`prove_tree`, `Scratch::find_nodes`, `RouteArena::load_nodes`, `find_*_nodes`, `counter_ir`), and `BlcVerify.lean` directly on preorder `&[Node]` / BLC bitstrings.
- **Zero circular dependencies & zero coupling to Layer 3 (`Blind`):** `limb` exports frozen, self-contained interfaces (`limb-py`, `limb-rpc-1`, `limb-counter-ir-1`, Lean verifier CLI) without importing any external orchestrator.
- **Immutable curated table indices:** `crates/limb-prove/src/curated_tables.txt` (`0..461`) is immutable; the 2,000 hit-ranked Tier-3 safe tables live separately in `extended_tables.txt`.
- **Pure β without η:** Every evaluator, prover, `.lam` parser, prelude combinator (`pow`, `mul`), and `limb golf` strategy enforces strict β-equivalence without η.
- **Self-contained Lean 4.36.0 formalization (`lean/`):**
  - **17-module native verifier (`target\lean\limb_verify.exe`)** supporting 10 streaming modes (`certs`, `links`, `routes`, `blc` [7 tags: `BN`/`B`/`BH`/`BR`/`BP`/`BA`/`BS`], `schemes`, `memory`, `patterns`, `rates`, `intersections`, `unitaries`) + C# parallel runner `scripts/verify_lean_parallel.ps1`.
  - **28 / 28 `.lean` files & 114 / 114 theorems audited (`scripts/audit_all_lean.ps1`):** `10` root kernel modules (`44` theorems) + `18` `lean/Theory/*` modules (`70` theorems), zero Mathlib dependencies, `0` warnings, `0` forbidden constructs, strictly `[propext, Classical.choice, Quot.sound]`.

## 2. Complete Module Map (`v0.5.0`)

| Crate / Path | Responsibility | Key Entry Points |
|---|---|---|
| `python/limb/oracle.py` | Independent literal reference oracle (< 300 LOC) | `decode_nat`, `encode_nat`, `parse_blc`, `normalize` |
| `python/limb/expr.py` | Pure-Python algebraic λ-expression DSL (arbitrary binder depth) | `compile_expr`, `evaluate_expr`, `ExpressionError`, `Result` |
| `python/limb/classes.py` | Pure-stdlib `mmap` reader for `NL-classes-1` (+ `NL-rigid-1` overlay) | `ClassIndex`, `Fact` |
| `tools/synth_tables.py` | Optional standalone SAT `Trap.Safe` table synthesizer (7 modes) | `build_cnf`, `is_safe_table`, `discover_table` |
| `crates/limb-codec` | Bijective codec (`encode_bounded`), BLC, `.lam` parser, pure-β `prelude`, Tromp `boxchar`, β-edges | `decode`, `encode`, `encode_bounded`, `blc`, `lambda`, `prelude`, `boxchar`, `edges` |
| `crates/limb-arith` | Exact affine progression rules + compressed paths & multi-step compiler | `catalog_with_paths`, `shortcut_with_path`, `project_into_buf`, `Compiler` |
| `crates/limb-eval` | 4 strong β-evaluators, symbolic grammar + `&[Node]` `blc_bits`, `ScanSeed` batch census | `Engine`, `Prepared`, `machine`, `need`, `dag`, `grammar`, `batch`, `compiled` |
| `crates/limb-prove` | CSR `FastTable`, 461+2,000 tables, `TriSigns`, fused `Queue`, `routes`, `patterns`, `rates`, `unitaries`, `synth_safe`, `demand_pos`, `schemes`, `memory`, `tree`, `counter_ir` | `Queue`, `prove_tree`, `synth_safe`, `find_unitary`, `prove_normal_demand`, `extract_counter_ir_nodes` |
| `crates/limb-ait` | Native BLC exhaustive census (`4..=35` 0-open), exact `BBλ(n)`, exact `Q0.128` Chaitin $\Omega$, Solomonoff/Levin | `enum_blc`, `census_range`, `bb_range`, `certify_omega`, `solomonoff_distribution` |
| `lean/` + `lean/Theory/` | Lean 4.36.0 verifier binary (17 modules, 10 modes) + 18-module theory suite (28 files / 114 theorems audited) | `scripts/verify_lean.ps1`, `scripts/audit_all_lean.ps1`, `scripts/verify_lean_parallel.ps1` |
| `crates/limb-index` | Inverse β-index, DP extraction, synthesis, `NL-classes-1`, `OMIT` forest, `bridges`, certified pure-β `golf` | `InverseIndex`, `best_expansion`, `synthesis`, `golf`, `classes::{builder,audit,reader,omit,bridges,fs}` |
| `crates/limb-cli` | Unified `limb` binary (`eval`, `codec`, `golf`, `census`, `prove`, `close`, `extract-ir`, `ait`, `classes`, `index`, `rpc`, `bench`) | `main.rs`, `cmd_prove.rs`, `cmd_prove_tree.rs`, `cmd_close.rs`, `cmd_extract_ir.rs`, `cmd_ait.rs`, `cmd_golf.rs`, `cmd_rpc.rs`, `json.rs` |
| `crates/limb-py` | Modular 11-file PyO3 extension (`limb._native`, **68 symbols**, `v0.5.0`) | `scripts/build_py.py`, `tests/test_{differential,py_api,py_v05,fuzz_differential,expr,classes,synth_tables}.py` |
