# Architecture Overview

`limb` is organized as a strictly **acyclic** 6-crate pure-core Rust workspace plus `limb-cli`, an optional PyO3 extension (`limb-py`), an independent Python reference oracle (`python/limb/oracle.py`), pure-Python algebraic DSL (`python/limb/expr.py`), stdlib `mmap` class reader (`python/limb/classes.py`), optional standalone SAT table synthesizer (`tools/synth_tables.py`), and a self-contained Lean 4.36.0 formal verification kernel + engine-theory suite (`lean/`).

## 1. Crate Dependency Graph

```text
          limb-codec   (LID u64/BigUint/blocks/partial, Node tape, DagTerm, BLC, .lam frontend, boxchar, β edges)
              │
              ▼
          limb-arith   (Affine rules a+bq -> c+eq, 2705-rule catalog, multi-step Compiler)
              │
              ▼
          limb-eval    (Machine, Need, Dag, Grammar/symbolic + direct &[Node] blc_bits, Engine, Prepared, batch)
              │
              ▼
          limb-prove   (461 curated + 2000 Tier-3 tables, TriSigns, fast Scratch, Queue, Routes, Patterns, Rates, Schemes, Memory)
          (+ lean/)    (15-module limb_verify.exe + 16-module lean/Theory/ formal suite)
             / \
            ▼   ▼
   limb-index   limb-ait   (6th wasm32-clean core crate: BLC census, exact BBλ, Q0.128 Chaitin Ω, Solomonoff/Levin)
   (InverseIndex, DP extract, synthesis, NL-classes-1, OMIT OpenForest, bridges, certified pure-β golf)
            \   /
             ▼ ▼
          limb-cli     |   limb-py (excluded from default workspace; optional PyO3 0.23.5 cdylib, 36 symbols)
```

### Design Rules
- **Pure core crates** (`limb-codec`, `limb-arith`, `limb-eval`, `limb-prove`, `limb-index`, `limb-ait`) keep OS/filesystem/Rayon paths gated under `#[cfg(not(target_arch = "wasm32"))]` and **all 6 compile cleanly on `wasm32-unknown-unknown`** with zero warnings.
- **First-class BLC/tree path:** External λ-terms and BLC enumerations enter `limb-eval` and `limb-prove` directly via `&[Node]` (`normalize_blc`, `symbolic_tree`, `normalize_compact_tree`, `Scratch::find_nodes`) without round-tripping through `BigUint` LIDs.
- **Zero circular dependencies & zero private-field coupling:** Every crate communicates strictly through public APIs.
- **Immutable curated table indices:** `crates/limb-prove/src/curated_tables.txt` (`0..461`) is immutable for historical certificate stability; the 2,000 hit-ranked Tier-3 safe tables live separately in `extended_tables.txt`.
- **Pure β without η:** Every evaluator, prover, `.lam` parser, and `limb golf` strategy enforces strict β-equivalence without η.
- **Self-contained Lean 4.36.0 formalization (`lean/`):**
  - **15-module native verifier (`target\lean\limb_verify.exe`)** (`Trap`, `Confluence`, `Verify` [Tier-1 zero-alloc `fastCheck` + closed-subterm `closedReader`, up to 4,096 consecutive binders], `Omega`, `Links`, `Recurrence`, `Height`, `Routes`, `BlcVerify`, `Theory/Common`, `Theory/Schemes`, `Theory/Memory`, `Theory/Patterns`, `Theory/Rates`, `Audit`) supporting streaming `certs`, `links`, `routes`, `blc`, `schemes`, `memory`, `patterns`, and `rates` modes + inline C# streaming parallel runner `scripts/verify_lean_parallel.ps1`.
  - **16-module engine-theory suite** (`lean/Theory/{Common,Tape,Church,Towers,Iterators,Inversion,Families,Closures,Passive,Traces,Demand,Separation,Schemes,Memory,Patterns,Rates}.lean`), zero Mathlib dependencies, `0 sorry`, 65 theorems axiom-audited by `scripts/verify_lean_theory.ps1`.

## 2. Complete Module Map (`v0.4.0`)

| Crate / Path | Responsibility | Key Entry Points |
|---|---|---|
| `python/limb/oracle.py` | Independent literal reference oracle (< 300 LOC) | `decode_nat`, `encode_nat`, `parse_blc`, `normalize` |
| `python/limb/expr.py` | Pure-Python algebraic λ-expression DSL (arbitrary binder depth) | `compile_expr`, `evaluate_expr`, `ExpressionError`, `Result` |
| `python/limb/classes.py` | Pure-stdlib `mmap` reader for `NL-classes-1` (+ `NL-rigid-1` overlay) | `ClassIndex`, `Fact` |
| `tools/synth_tables.py` | Optional standalone SAT `Trap.Safe` table synthesizer (7 modes) | `build_cnf`, `is_safe_table`, `discover_table` |
| `crates/limb-codec` | Bijective codec, BLC, `.lam` parser/formatter, Tromp `boxchar`, preorder tape, β-edges | `decode`, `encode`, `blc`, `lambda`, `boxchar`, `edges` |
| `crates/limb-arith` | Exact affine progression rules & multi-step compiler | `catalog`, `project_into`, `shortcut`, `Compiler` |
| `crates/limb-eval` | 4 strong β-evaluators, symbolic grammar + direct `&[Node]` `blc_bits`, batch census | `Engine`, `Prepared`, `machine`, `need`, `dag`, `grammar`, `batch`, `compiled` |
| `crates/limb-prove` | 461 curated + 2,000 Tier-3 tables, `TriSigns`, `fast`, `Queue`, `routes`, `patterns`, `rates`, `schemes`, `memory`, `meet`, `rigid` | `TriSigns`, `Queue`, `Scratch::{find_nodes,find_deep}`, `find_pattern`, `find_rate`, `find_scheme_multiphase`, `extended_tables` |
| `crates/limb-ait` | Native BLC exhaustive census, exact `BBλ(n)`, exact $2^{-128}$ Chaitin $\Omega$, Solomonoff/Levin | `enum_blc`, `census_range`, `bb_range`, `certify_omega`, `solomonoff_distribution` |
| `lean/` + `lean/Theory/` | Lean 4.36.0 verifier binary (15 linked modules) + engine theory (16 modules) | `scripts/verify_lean.ps1`, `scripts/verify_lean_parallel.ps1`, `scripts/verify_lean_theory.ps1` |
| `crates/limb-index` | Inverse β-index, DP extraction, synthesis, `NL-classes-1`, `OMIT` forest, `bridges`, certified pure-β `golf` | `InverseIndex`, `best_expansion`, `synthesis`, `golf`, `classes::{builder,audit,reader,omit,bridges,fs}` |
| `crates/limb-cli` | Unified `limb` binary (`eval`, `codec`, `golf`, `census`, `prove`, `close`, `ait`, `classes`, `index`, `bench`) | `main.rs`, `cmd_prove.rs`, `cmd_close.rs`, `cmd_ait.rs`, `cmd_golf.rs`, `cmd_classes.rs`, `bench.rs` |
| `crates/limb-py` | Modular 7-file PyO3 extension (`limb._native`, 36 symbols) | `scripts/build_py.py`, `tests/test_{differential,py_api,expr,classes,synth_tables}.py` |
