# Architecture Overview

`limb` is organized as a strictly **acyclic** Rust workspace plus an independent Python reference oracle (`python/limb/oracle.py`), pure-Python algebraic DSL (`python/limb/expr.py`), stdlib `mmap` class reader (`python/limb/classes.py`), and a self-contained Lean 4.36.0 formal verification kernel + engine-theory suite (`lean/`).

## 1. Crate Dependency Graph

```text
          limb-codec   (LID u64/BigUint/blocks/partial, Node tape, DagTerm, BLC, β edges)
              │
              ▼
          limb-arith   (Affine rules a+bq -> c+eq, 2705-rule catalog, multi-step Compiler)
              │
              ▼
          limb-eval    (Machine, Need, Dag, Grammar/symbolic, Engine, Prepared, batch, compiled)
              │
              ▼
          limb-prove   (461 safe tables, flat fast prover, parallel Queue, H/R Routes, meets, rigid Ω)
          (+ lean/)    (9-module trust kernel + 14-module lean/Theory/ formal suite)
              │
              ▼
          limb-index   (InverseIndex, DP extract, witness synthesis, NL-classes-1 builder/auditor)
             / \
            ▼   ▼
     limb-cli   limb-py (excluded from default workspace; optional PyO3 0.23.5 cdylib)
```

### Design Rules
- **Pure core crates** (`limb-codec`, `limb-arith`, `limb-eval`, `limb-prove`, `limb-index`) keep OS/filesystem/Rayon paths gated under `#[cfg(not(target_arch = "wasm32"))]` and **all 5 compile cleanly on `wasm32-unknown-unknown`** with zero warnings.
- **First-class BLC/tree path:** External λ-terms enter `limb-eval` directly via `limb_codec::blc::parse_into -> &[Node]` without round-tripping through `BigUint` LIDs (70×+ faster on BLC corpora).
- **Zero circular dependencies & zero private-field coupling:** Every crate communicates strictly through public APIs.
- **Python isolation:** `crates/limb-py` is excluded from default workspace members so pure Rust and `wasm32` builds never require Python development headers, while `scripts/build_py.py` builds `limb._native` cleanly on demand.
- **Self-contained Lean 4.36.0 formalization (`lean/`):**
  - **9-module trust kernel** (`Trap`, `Confluence`, `Verify`, `Omega`, `Links`, `Recurrence`, `Height`, `Routes`, `Audit`) linked into `target\lean\limb_verify.exe` with `certs`, `links`, and `routes` streaming modes (up to 262 consecutive binders).
  - **14-module engine-theory suite** (`lean/Theory/{Common,Tape,Church,Towers,Iterators,Inversion,Families,Closures,Passive,Traces,Demand,Separation,Schemes,Memory}.lean`), zero Mathlib dependencies, `0 sorry`, 61 theorems axiom-audited by `scripts/verify_lean_theory.ps1`.

## 2. Complete Module Map (`v0.2.0`)

| Crate / Path | Responsibility | Key Entry Points |
|---|---|---|
| `python/limb/oracle.py` | Independent literal reference oracle (< 300 LOC) | `decode_nat`, `encode_nat`, `parse_blc`, `normalize` |
| `python/limb/expr.py` | Pure-Python algebraic λ-expression DSL (arbitrary binder depth) | `compile_expr`, `evaluate_expr`, `ExpressionError`, `Result` |
| `python/limb/classes.py` | Pure-stdlib `mmap` reader for `NL-classes-1` (+ `NL-rigid-1` overlay) | `ClassIndex`, `Fact` |
| `crates/limb-codec` | Bijective codec, BLC parser/formatter, preorder tape, β-edges | `decode`, `encode`, `blocks`, `partial`, `blc`, `edges` |
| `crates/limb-arith` | Exact affine progression rules & multi-step compiler | `catalog`, `project_into`, `shortcut`, `Compiler` |
| `crates/limb-eval` | 4 strong β-evaluators, symbolic grammar, batch census, compiled runner | `Engine`, `Prepared`, `machine`, `need`, `dag`, `grammar`, `batch`, `compiled` |
| `crates/limb-prove` | 461 safe tables, flat `fast` prover, parallel `Queue`, `H`/`R` `routes`, `meet`, `rigid`, `cert` | `Queue`, `Plan`, `Scratch`, `search_route`, `Groups`, `CertBatch` |
| `lean/` + `lean/Theory/` | Lean 4.36.0 verifier kernel (9 modules) + formal engine theory (14 modules) | `scripts/verify_lean.ps1`, `scripts/verify_lean_theory.ps1` |
| `crates/limb-index` | Inverse β-index, DP extraction, synthesis, `NL-classes-1` builder/reader/auditor | `InverseIndex`, `best_expansion`, `synthesis`, `classes::{builder,audit,reader,fs}` |
| `crates/limb-cli` | Unified `limb` binary (`eval`, `codec`, `census`, `prove`, `classes`, `index`, `bench`) | `main.rs`, `cmd_prove.rs`, `cmd_classes.rs`, `bench.rs` |
| `crates/limb-py` | Modular 7-file PyO3 extension (`limb._native`, 34 symbols) | `scripts/build_py.py`, `tests/test_{differential,py_api,expr,classes}.py` |
