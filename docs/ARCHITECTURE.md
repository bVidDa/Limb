# Architecture Overview (`v1.1.0`)

`Limb-TILC` is organized as a strictly **acyclic** 6-crate pure-core Rust workspace plus `limb-cli` (including the `limb rpc` NDJSON server and `limb extract-ir`), two excluded standalone optional bridges (`crates/limb-py` 68-symbol PyO3 extension and `crates/limb-blind` pure-$\beta$ `Blind` accelerator), an independent Python reference oracle (`python/limb/oracle.py`), pure-Python algebraic DSL (`python/limb/expr.py`), stdlib `mmap` class reader (`python/limb/classes.py`), optional standalone SAT table synthesizer (`tools/synth_tables.py`), and a self-contained 44-file Lean 4.37.0 formal verification kernel + engine-theory suite (`lean/`).

## 1. Crate Dependency Graph

```text
          limb-codec   (LID u64/BigUint/encode_bounded, Node tape, dag_to_nodes, BLC, .lam frontend, pure-β prelude, boxchar, β edges)
              │
              ▼
          limb-arith   (Affine rules a+bq -> c+eq, 2705-rule catalog + exact paths, shortcut_with_path, Compiler)
              │
              ▼
          limb-eval    (Machine + run_blc_width, Need, Dag + run_proof, Grammar [Const/Wrap/Dead/NeutralWrap/SelfIter/EvenBlock + SizeRank + blc_bits], ScanSeed batch)
              │
              ▼
          limb-prove   (CSR FastTable, 461+2000 tables, wide_table_search, TriSigns, fused Queue, Routes, demand Patterns,
                        Rates, Unitaries, cdcl [GC] + 3-tier synth_safe [Style::Absorb], demand_pos [EagerSmartDemand], multi-hole Schemes, Memory,
                        IndSchemes [IH/IR], CounterMarks + counter_marks_synth/ [CDCL Tag P], IndexedMarks [Tag R/I + u128 gfp + peel_gfp + 2-var CDCL sat/],
                        Towers2 [Tag M/F/C], SimpleTypes [BT], IterateClasses, Peel [BW], LambdaI [BLI], Ctl [BCTL], Relay [BRy], TreeProver/prove_tree, counter_ir)
          (+ lean/)    (29-module limb_verify.exe [17 modes] + 4-module OmegaVerify + SelfIter + SimpleTypes + DecoratedChurch + LambdaI/NonErasing/Ctl/Relay; 44/44 files / 283/283 audited theorems)
             / \
            ▼   ▼
   limb-index   limb-ait   (6th wasm32-clean core crate: 0-open BLC 4..=43 + certs + extract-certs, BBλ(40..43), Q0.128 Ω(43) [v3 norm + R_v7 div], Solomonoff/Levin)
   (InverseIndex, DP extract, synthesis, NL-classes-1, OMIT OpenForest, bridges, certified pure-β golf + GolfResult::link_steps)
            \   /
             ▼ ▼
          limb-cli     |   excluded standalone crates: crates/limb-py (PyO3 0.23.5, 68 symbols), crates/limb-blind (opt-in Blind::Pool accelerator)
```

### Design Rules
- **Pure core crates (`wasm32`-clean, 5 external deps):** `limb-codec`, `limb-arith`, `limb-eval`, `limb-prove`, `limb-index`, and `limb-ait` gate Rayon/FS under `#[cfg(not(target_arch = "wasm32"))]`, compile cleanly on `wasm32-unknown-unknown` with zero warnings and zero floats, and keep root `Cargo.lock` strictly at 5 direct external dependencies (`num-bigint`, `num-integer`, `num-traits`, `rayon`, `smallvec`).
- **Zero `u64` ceiling on `&[Node]` paths:** External λ-terms and BLC programs enter `limb-eval`, `limb-prove`, and `BlcVerify.lean` directly on preorder `&[Node]` slices or BLC bitstrings.
- **Standalone autonomy (`crates/limb-blind` excluded):** Root `Limb` has zero dependency on `Blind` or `Plim`. `crates/limb-blind` is an independent excluded crate (`[workspace]`, `wasm32`-clean, 0 floats in `src/`) that accelerates canonical compiled `Blind` PIDs and `peid-to-lid` terms when sibling `../Blind` (or GitHub tag via `scripts/switch_blind_deps.ps1`) is present.
- **Immutable curated table indices (`0..461`):** `crates/limb-prove/src/curated_tables.txt` is append-frozen; the 2,000 Tier-3 safe tables live in `extended_tables.txt`.
- **Pure $\beta$ without $\eta$:** Every evaluator, prover, `.lam` parser, prelude combinator, `SelfIter`/`NeutralWrap` rule, `limb golf` strategy, and `limb-blind` fast path enforces strict $\beta$-equivalence.
- **Self-contained Lean 4.37.0 formalization (`lean/`):**
  - **29-module native verifier (`target\lean\limb_verify.exe`)** supporting 17 streaming modes (`certs`, `links`, `routes`, `blc` [`--jobs N` / `--sorted`, 20 tags: `BN`/`B`/`BH`/`BR`/`BP`/`BA`/`BS`/`BU`/`BNR`/`BI`/`BInd`/`BC`/`BIx`/`BT2`/`BT`/`BE`/`BW`/`BLI`/`BCTL`/`BRy`], `schemes`, `memory`, `patterns`, `rates`, `intersections`, `unitaries`, `indschemes`, `countermarks`, `indexedmarks`, `towers2`, `lambdai`, `ctl`, `relay`) + parallel runner `scripts/verify_lean_parallel.ps1`.
  - **44 / 44 `.lean` files & 283 / 283 theorems audited (`scripts/audit_all_lean.ps1`):** `15` root kernel modules (incl. `BlcParallel` and 4-module `OmegaVerify`) + `29` `lean/Theory/*` modules (incl. `SimpleTypes`, `DecoratedChurch`, `LambdaI`, `NonErasing`, `Ctl`, `Relay`), zero Mathlib dependencies, `0` warnings, `0` forbidden constructs, strictly `[propext, Classical.choice, Quot.sound]`.

## 2. Complete Module Map (`v1.1.0`)

| Crate / Path | Responsibility | Key Entry Points |
|---|---|---|
| `python/limb/oracle.py` | Independent literal reference oracle (< 300 LOC) | `decode_nat`, `encode_nat`, `parse_blc`, `normalize` |
| `python/limb/expr.py` | Pure-Python algebraic λ-expression DSL | `compile_expr`, `evaluate_expr`, `ExpressionError`, `Result` |
| `python/limb/classes.py` | Pure-stdlib `mmap` reader for `NL-classes-1` (+ `NL-rigid-1`) | `ClassIndex`, `Fact` |
| `tools/synth_tables.py` | Optional standalone SAT `Trap.Safe` table synthesizer (7 modes) | `build_cnf`, `is_safe_table`, `discover_table` |
| `crates/limb-codec` | Bijective codec (`encode_bounded`), `dag_to_nodes`, BLC, `.lam`, pure-β `prelude`, `boxchar`, β-edges | `decode`, `encode`, `encode_bounded`, `dag_to_nodes`, `blc`, `lambda`, `prelude`, `boxchar`, `edges` |
| `crates/limb-arith` | Exact affine progression rules + compressed paths & multi-step compiler | `catalog_with_paths`, `shortcut_with_path`, `project_into_buf`, `Compiler` |
| `crates/limb-eval` | 4 strong β-evaluators (`run_blc_width`, `Graph::run_proof`), symbolic `Const`/`Wrap`/`Dead`/`NeutralWrap`/`SelfIter`/`EvenBlock` (`SizeRank`), `ScanSeed` batch | `Engine`, `Prepared`, `machine`, `need`, `dag`, `grammar`, `symbol`, `self_iter`, `even_blocks`, `batch`, `compiled` |
| `crates/limb-prove` | CSR `FastTable`, `wide_table_search`, `Queue`, `routes`, `patterns`, `rates`, `unitaries`, `cdcl`+`synth_safe`, `demand_pos`, `schemes`, `memory`, `ind_schemes`, `counter_marks`, `indexed_marks`, `towers2`, `typed`, `iterate_classes`, `peel`, `lambda_i`, `ctl`, `relay`, warm `TreeProver`/`prove_tree`, `counter_ir` | `Queue`, `TreeProver`, `prove_tree`, `synth_safe_deep`, `find_counter_mark`, `find_indexed_mark`, `find_towers2`, `find_ind_scheme`, `prove_simple_type_nodes`, `prove_iterate_class_nodes`, `find_lambda_i_nodes`, `find_ctl_nodes`, `find_relay_nodes`, `demand_eval_eager_nodes`, `extract_counter_ir_nodes` |
| `crates/limb-ait` | Native BLC census (`4..=43` 0-open + `certs`, dead-outer-λ + NF bijection, `extract-certs`), exact `BBλ(40..43)`, `Q0.128` $\Omega(43)$ (`omega_norm` v3 + `R_v7`), Solomonoff/Levin | `enum_blc`, `census_range`, `bb_range`, `certify_omega`, `solomonoff_distribution`, `certs::write_blc_pool` |
| `lean/` + `lean/Theory/` | Lean 4.37.0 verifier binary (29 modules, 17 modes, parallel `blc --jobs`) + 4-module `OmegaVerify` + 29-module theory suite (44 files / 283 theorems) | `scripts/verify_lean.ps1`, `scripts/audit_all_lean.ps1`, `scripts/verify_lean_parallel.ps1` |
| `crates/limb-index` | Inverse β-index, DP extraction, synthesis, `NL-classes-1`, `OMIT` forest, `bridges`, certified pure-β `golf` (`link_steps`) | `InverseIndex`, `best_expansion`, `synthesis`, `golf`, `classes::{builder,audit,reader,omit,bridges,fs}` |
| `crates/limb-cli` | Unified `limb` binary (`eval`, `codec`, `golf`, `census`, `prove [--blc-file]`, `close`, `extract-ir`, `ait [extract-certs]`, `classes`, `index`, `rpc`, `bench`) | `main.rs`, `cmd_prove.rs`, `cmd_prove_tree.rs`, `cmd_prove_blc.rs`, `cmd_close.rs`, `cmd_close_v11.rs`, `cmd_extract_certs.rs`, `cmd_extract_ir.rs`, `cmd_ait.rs`, `cmd_golf.rs`, `cmd_rpc.rs`, `json.rs` |
| `crates/limb-py` | Excluded PyO3 extension (`limb._native`, 68 symbols, `limb-tilc`) | `scripts/build_py.py`, `tests/test_{differential,py_api,py_ait_golf,fuzz_differential,expr,classes,synth_tables}.py` |
| `crates/limb-blind` | Excluded standalone opt-in `Blind::Pool` accelerator (`wasm32`-clean, 0 floats in `src/`) | `BlindSession`, `recognize_compiled_pid`, `try_eval_compiled_pid`, `tests/parity.rs`, `examples/bench_blind.rs` |
