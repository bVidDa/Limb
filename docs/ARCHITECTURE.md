# Architecture Overview (`v1.2.1-rc2`)

`Limb-TILC` is organized as an **acyclic** 6-crate pure-core Rust workspace plus `limb-cli` (`limb rpc` NDJSON server and `limb extract-ir`), two excluded standalone bridges (`crates/limb-py` PyO3 extension and `crates/limb-blind` pure-$\beta$ `Blind` accelerator), an independent Python reference oracle (`python/limb/oracle.py`), pure-Python algebraic DSL (`python/limb/expr.py`), stdlib `mmap` class reader (`python/limb/classes.py`), optional SAT table synthesizer (`tools/synth_tables.py`), and a self-contained Lean 4.37.0 formal verification kernel and theory suite (`lean/`).

## 1. Crate Dependency Graph

```text
          limb-codec   (LID u64/BigUint/encode_bounded, Node tape, dag_to_nodes, BLC, .lam frontend, pure-β prelude, boxchar, β edges)
              │
              ▼
          limb-arith   (Affine rules a+bq -> c+eq, 2705-rule catalog + exact paths, shortcut_with_path, Compiler)
              │
              ▼
          limb-eval    (Machine + run_blc_width, Need, Dag + run_proof, Grammar [Const/Wrap/Dead/NeutralWrap/SelfIter/EvenBlock + SizeRank], ScanSeed)
              │
              ▼
          limb-prove   (Divergence: CSR FastTable 461+2000, TriSigns Queue, Routes, Patterns, Rates, Unitaries, CDCL synth_safe,
                        Schemes, Memory, IndSchemes, CounterMarks, IndexedMarks [PeelGfp-256], Towers2, Peel, LambdaI, Ctl [ext], Relay,
                        IsolatedPump, TauMarks, HoleReturn, WordMachines, BohmLoop [BBL: IF/IF2/RB1A/RB1B/PL/MPL], PreTrap v2 [BPT],
                        CounterLoop [BCL: S1/S2 + IndPeel S4C/D/E], KrivineParam [BKP], KrivineParamSteps [BKS], AppRepPeel [BAR],
                        KrivinePds [BPDS], KConveyor [BKC], NonErasingPeel [BLIP], EtaPostpone [BEta];
                        Normalization: SimpleTypes [BT], IterateClasses [BE], ExponentStack [BExp], EndoClasses v4 [BEndo], DemandNorm [BDem],
                        SystemF [BSF], DagNorm [BDN], KAlgebraNorm [BKAlg])
          (+ lean/)    (Independent Lean 4.37.0 kernel: limb_verify.exe + BlcVerify/BlcVerifyExt/BlcParallel + OmegaVerify + Theory/*)
             / \
            ▼   ▼
   limb-index   limb-ait   (6th wasm32-clean core crate: BLC 4..=46 census + certs, BBλ(40..43), Q0.128 Ω(43), Solomonoff/Levin)
   (InverseIndex, DP extract, synthesis, NL-classes-1, OMIT OpenForest, bridges, certified pure-β golf + GolfResult::link_steps)
            \   /
             ▼ ▼
          limb-cli     |   excluded standalone crates: crates/limb-py (PyO3, limb-tilc), crates/limb-blind (opt-in Blind::Pool accelerator)
```

### Core Design Rules
- **Pure core crates (`wasm32`-clean, 5 external deps):** `limb-codec`, `limb-arith`, `limb-eval`, `limb-prove`, `limb-index`, and `limb-ait` gate Rayon/FS under `#[cfg(not(target_arch = "wasm32"))]`, compile cleanly on `wasm32-unknown-unknown` with zero warnings and zero floats, and keep root `Cargo.lock` strictly at 5 external dependencies (`num-bigint`, `num-integer`, `num-traits`, `rayon`, `smallvec`).
- **Zero `u64` ceiling on `&[Node]` paths:** External $\lambda$-terms and BLC bitstrings enter `limb-eval`, `limb-prove`, and `BlcVerify.lean` directly on preorder `&[Node]` slices or BLC bitstrings.
- **Standalone autonomy (`crates/limb-blind` excluded):** Root `Limb` has zero dependency on `Blind` or `Plim`. `crates/limb-blind` is an excluded standalone workspace (`wasm32`-clean, zero floats in `src/`) that accelerates compiled `Blind` PIDs when sibling `../Blind` is present.
- **Immutable curated table indices (`0..461`):** `crates/limb-prove/src/curated_tables.txt` is append-frozen; Tier-3 safe tables live in `extended_tables.txt`.
- **Pure $\beta$ without $\eta$:** Every evaluator, prover, `.lam` parser, prelude combinator, `limb golf` strategy, and `limb-blind` fast path enforces strict pure $\beta$-equivalence.

## 2. Lean 4.37.0 Theory Families & TCB Boundary

All **81 / 81** Lean verification modules (`16` root + `65` `Theory/*`, `382 / 382` audited theorems, `40` BLC certificate tags) compile with zero Mathlib dependencies, zero warnings (`-DwarningAsError=true`), zero `sorry`/`axiom`/`partial`/`unsafe`/`native_decide`, and depend strictly on Lean's standard kernel axioms `[propext, Classical.choice, Quot.sound]`.

| Family | Lean Modules (`lean/` & `lean/Theory/`) | Wire Tags / Role |
|---|---|---|
| **Core Kernel & Bridge** | `Trap`, `Confluence`, `Verify`, `Omega`, `Links`, `Recurrence`, `Height`, `Routes`, `BlcVerify`, `BlcVerifyExt`, `BlcParallel`, `Audit` | `B`, `BN`, `BH`, `BR`, parallel `limb_verify blc --jobs N`, axiom & soundness audit |
| **Normalization Theory** | `SimpleTypes` (`BT`), `DecoratedChurch` (`BE`), `ExponentStack` (`BExp`), `EndoClassesCore` + `EndoClasses` (`BEndo`), `DemandNormCore` + `DemandNorm` (`BDem`), `SystemF` (`BSF`), `DagNorm` (`BDN`), `KAlgebraNorm` (`BKAlg`) | STLC, Decorated Church, ExponentStack, `EndoClasses` v4 (`ClsUnion`/`IterCycle`/`D <k>` `iterDev`/`ClsTop`/`ClsInter`/`S^(m)`), closure-interned demand normalization, Girard–Tait System F / $F_\omega$ (`CR` over `Prop` & higher kinds), hash-consed DAG normal-form witnesses, affine `K`-algebra DAG rewriting |
| **Divergence & Lower-Bound Theory** | `Schemes`, `Patterns`, `Rates`, `Unitaries`, `Intersections`, `IndSchemes`, `CounterMarks`, `IndexedMarks`, `Towers2`, `LambdaI`, `NonErasing`, `Ctl`, `Relay`, `IsolatedPump`, `TauMarks`, `HoleReturn`, `WordMachines*` (8 mods), `BohmLoopWeak` + `BohmLoopMulti` + `BohmLoop`, `PreTrap`, `CounterLoopCore` + `CounterLoop` + `CounterLoopIndPeel`, `KrivineParam`, `KrivineParamStepsCore` + `KrivineParamSteps`, `AppRepPeel`, `KrivinePds`, `KConveyor`, `NonErasingPeel`, `EtaPostpone`, `BetaLength`, `NormalOrder`, `Memory`, `SelfIter` | `BS`, `BP`, `BA`, `BU`, `BNR`, `BI`, `BInd`, `BC`, `BIx`, `BT2`, `BW`, `BLI`, `BCTL`, `BRy`, `BIP`, `BTM`, `BHR`, `BWM`, `BBL`, `BPT`, `BCL` (`S1`/`S2`/`S4C`/`S4D`/`S4E`), `BKP`, `BKS`, `BAR`, `BPDS`, `BKC`, `BLIP` (`P`/`N`), `BEta` (divergence-only pure-$\beta$ $\eta$-postponement), plus `λI` normal-order β-length lower bounds |
| **AIT & Chaitin's $\Omega_\lambda$** | `OmegaCore`, `OmegaNormVerify`, `OmegaDivVerify`, `OmegaVerify` | Exact `Q0.128` certified interval for $\Omega_\lambda$ (`max_bits = 43`, 1 ULP `K_closed`) |

### Trusted Computing Base (TCB) Boundary
- **Inside TCB:** Lean 4.37.0 kernel, the operational definition of pure-$\beta$ reduction (`Beta`, `Steps`, `HasNormalForm`, `parseBlc`), and the soundness theorems in `lean/` + `lean/Theory/`.
- **Outside TCB (untrusted certificate producers):** All Rust provers (`limb-prove`, `limb-eval`, `limb-cli`) emit checkable witnesses; any bug in a Rust prover is caught by `limb_verify.exe`.
- **Strictly Offline Discovery Oracle (NOT in TCB):** Exact Gonthier–Abadi–Lévy (1992) Lamping optimal sharing-graph reduction (`gal_exact` / `gal_demand` / `gal_root_demand`, used in [`docs/HOLDOUT_44.md`](HOLDOUT_44.md) and survivor sweeps) is **never** inside the Lean TCB; formalization of Asperti–Guerrini oracle soundness is intentionally excluded in favor of compact Lean-checked normalizers (`BSF`, `BEndo`, `BDem`, `BT`, `BE`, `BN`).

## 3. Workspace Module Map (`v1.2.1-rc2`)

| Path | Responsibility | Key Entry Points |
|---|---|---|
| `python/limb/{oracle,expr,classes}.py` | Independent literal reference oracle, algebraic $\lambda$-DSL, `mmap` `NL-classes-1` reader | `normalize`, `compile_expr`, `ClassIndex` |
| `tools/synth_tables.py` | Optional standalone SAT `Trap.Safe` table synthesizer (7 modes) | `build_cnf`, `is_safe_table`, `discover_table` |
| `crates/limb-codec` | Bijective `nuevo-lambda` codec, `dag_to_nodes`, BLC, `.lam`, pure-$\beta$ prelude, β-edges | `decode`, `encode_bounded`, `blc`, `lambda`, `prelude` |
| `crates/limb-arith` | Exact affine progression rules + compressed paths & multi-step compiler | `catalog_with_paths`, `shortcut_with_path`, `Compiler` |
| `crates/limb-eval` | 4 strong β-evaluators (`Machine`, `Need`, `Dag`, `Grammar`), symbolic rules, `ScanSeed` | `Engine`, `Prepared`, `dag`, `grammar`, `self_iter` |
| `crates/limb-prove` | All divergence & normalization certifiers (incl. `bohm_loop`, `bohm_loop_multi`, `demand_norm`, `endo_classes`, `system_f`, `pretrap`, `counter_loop`, `krivine_param`, `krivine_steps`, `app_rep_peel`, `krivine_pds`, `k_conveyor`, `non_erasing_peel`, `dag_norm`, `k_algebra`, `eta_postpone`) & `TreeProver` | `Queue`, `TreeProver`, `prove_tree`, `prove_system_f_blc`, `extract_counter_ir_nodes` |
| `crates/limb-ait` | Exhaustive BLC census (`4..=46`), `BBλ(40..43)`, `Q0.128` $\Omega(43)$, Solomonoff/Levin | `enum_blc`, `census_range`, `bb_range`, `certify_omega` |
| `crates/limb-index` | Inverse β-index, DP extraction, synthesis, `NL-classes-1`, `OMIT` forest, certified pure-β `golf` | `InverseIndex`, `synthesis`, `golf`, `classes` |
| `crates/limb-cli` | Unified `limb` binary (`eval`, `codec`, `golf`, `census`, `prove`, 3-tier `close`, `extract-ir`, `ait`, `classes`, `index`, `rpc`, `bench`) | `main.rs`, `cmd_close.rs`, `cmd_close_v121.rs` (fused Stage 6d/6e), `cmd_prove.rs`, `cmd_rpc.rs` |
| `crates/limb-py`, `crates/limb-blind` | Excluded PyO3 extension (`limb._native`) & opt-in `Blind::Pool` accelerator | `scripts/build_py.py`, `BlindSession` |
