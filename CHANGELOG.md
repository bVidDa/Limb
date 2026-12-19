# Changelog

All notable changes to `Limb-TILC` (`github.com/bVidDa/Limb`) are documented in this file.

## [1.2.0-rc3] - 2026-12-19

### Added
- **Four New Pure-β Lean 4.37.0 Provers & Extensions (`31` BLC Certificate Tags, `68 / 68` Lean Modules / `345 / 345` Theorems):**
  - **Finite-Preorder Semantic Traps (`BPT` / `PreTrap`):** `lean/Theory/PreTrap.lean` + `crates/limb-prove/src/pretrap.rs` (finite preordered applicative models $D = \{0,\dots,m\}$ with `m ≤ 9`, SAT-synthesized via zero-intermediate-var `(Lam-Beta)` on `cdcl::Sat` and gated by independent `u8`-bitmask verification; closes `H_nf H_nf`, `T_AA`, `[0, 1B)` LID `523137321` + 1 extra 1B LID, `BLC 45` `o45#8/15/16`, and `BLC 46` `o46#11/28/32/57`).
  - **Multi-Hole `PairLoop(K)` (`BBL MPL`) & Sound Erasing `GenIterF2` (`BBL IF2`):** `lean/Theory/BohmLoopMulti.lean`, updated `lean/Theory/BohmLoop.lean`, `crates/limb-prove/src/bohm_loop_multi.rs`, and `crates/limb-prove/src/bohm_loop.rs` (100% 1-way pure-β `Plus` + `Subterm` multi-hole pair loop closing `LID 545200425` / `B46_55`, `W_67`, `A L(L(m) m) B`, plus sound erasing `K(b (K c))` `GenIterF2` closing `[0, 1B)` LIDs `977225505` & `977225553` in `< 1 ms`).
  - **General Parametric Unary Counter Loops (`BCL`: `S1` + `S2`):** `lean/Theory/CounterLoopCore.lean`, `lean/Theory/CounterLoop.lean`, and `crates/limb-prove/src/counter_loop/{mod,s2}.rs` (1-stack `S1` & multi-phase 2-stack symmetric-peel `S2` over `W^(k*n+d) base`; closes `[0, 1B)` LIDs `699505641` & `905624505`, `4` `BLC 45` targets, and `9` `BLC 46` targets incl. `B46_21` via `BW ... BCL S2` at `~7.9 ms/term`).
  - **Girard–Tait System F / $F_\omega$ Normalization (`BSF`):** `lean/Theory/SystemF.lean` + `crates/limb-prove/src/system_f/{mod,synth}.rs` (Reducibility Candidates `CR` over `Prop` with higher kinds `Kind ::= * | k1 -> k2`, certifying pure-β strong normalization of polymorphic & CPS/$T^7$ terms incl. `Fc2_Fc2_36b`, `Fc2_40b`, and `LID 421127865`).
  - **Unified `BlcVerifyExt.lean` / `BlcVerify.lean` & CLI Wiring:** Wired `BPT`, `BCL` (including `BW`/`BLI L` wrappers), `BBL MPL`/`IF2`, and `BSF` into `BlcVerifyExt.lean`, `BlcVerify.lean` (`31` BLC tags), `TreeCert`, `cmd_close_v12.rs`, `cmd_close.rs`, and `cmd_prove_blc.rs`.
- **Documentation (`docs/HOLDOUT_44.md`, refreshed `README.md`, `docs/ARCHITECTURE.md`, `docs/DEAD_ENDS.md`):** Added complete technical dossier on sole `BLC 44` open term `LID 273275001` (`4.832 × 10^28` megas / `L60`) and refreshed architecture & dead-end references.

### Fixed
- Fixed `TreeProver` `BW` guard in `crates/limb-prove/src/tree.rs` (`if pre_paths.is_empty() && req_path == "r"`), immediately closing `B46_28` via `BW + BIx`.
- Added `OmegaCore` to `scripts/verify_lean.ps1` native linker list for `Theory/PreTrap` (`55`-module native `target/lean/limb_verify.exe`).
- Bumped workspace, `limb-py`, `limb-blind` (`1.2.0-rc2 → 1.2.0-rc3`), and `pyproject.toml` (`1.2.0rc3`).

### Verified
- **`BLC 44` (`frontier44.csv`):** `13 / 14` rows closed in `18.81 s` → **`1` open (`273275001`)**, **`13 / 13` (`100 %`) verified live in Lean 4.37.0** (`7.28 s`, `EXIT=0`).
- **`BLC 45` (`open45.csv`, `61` open):** closed **`41 / 61` (`67.2 %`)** in `43.05 s` → **`20` open** (`27 → 20`), **`41 / 41` (`100 %`) verified live in Lean** (`0.67 s`, `EXIT=0`: `BEndo:12, B:5, BC:5, BHR:4, BIx:4, BCL:4, BPT:3, BCTL:2, BLI:1, BBL:1`).
- **`BLC 46` (`open46.csv`, `162` open):** closed **`114 / 162` (`70.4 %`)** in `191.45 s` → **`48` open** (`62 → 48`), **`114 / 114` (`100 %`) verified live in Lean** (`29.83 s`, `EXIT=0`: `BEndo:46, BIx:16, B:10, BC:9, BCL:8, BCTL:5, BP:4, BInd:3, BI:3, BW:3, BPT:2, BHR:2, BBL:1, BLI:1, BDem:1`).
- **First Billion `[0, 1B)` (`limb close` on `197` LIDs):**
  - Default (`43.81 s`): closed **`120 / 197` (`60.91 %`)** → **`[0, 100M): 0`**, **`[0, 200M): 0`**, **`[0, 500M): 24`**, **`[0, 1B): 77` (`83 → 77`, `99.9999923 %`)**, **`120 / 120` (`100 %`) verified live in Lean** (`8.14 s`, `EXIT=0`).
  - `--fast` (`8.88 s`): closed **`80 / 197` (`40.61 %`)** → `117` open (`[0, 500M): 36`), **`80 / 80` (`100 %`) verified live in Lean** (`0.19 s`, `EXIT=0`).
- **Lean 4.37.0 full audit (`scripts/audit_all_lean.ps1`):** `68 / 68` modules (`16` root + `52` Theory), `345 / 345` theorems (`117` root + `228` theory), `0` warnings, `0` forbidden keywords, standard axioms only (`30.6 s`); 55-module native `target/lean/limb_verify.exe` rebuilt.
- **Full quality gate (`scripts/fast_check.ps1`, `LIMB_REQUIRE_LEAN=1`):** `35/35` Python tests, `290/290` Rust tests (`285` workspace + `5` `limb-blind`), `fmt`/`clippy -D warnings`/`wasm32` clean, `0` floats in core crates, root `Cargo.lock` == `18` packages (`5` direct external core deps), `< 1,000` physical LOC on every file.

## [1.2.0-rc2] - 2026-12-19

### Added
- **Two New Pure-β Lean 4.37.0 Provers + EndoClasses v3 + Extended CTL (`28` BLC Certificate Tags, `63 / 63` Lean Modules / `334 / 334` Theorems):**
  - **Pure-β `BohmLoop` (`BBL`: `IF`/`RB1A`/`RB1B`/`PL`):** `lean/Theory/BohmLoopWeak.lean`, `lean/Theory/BohmLoop.lean`, and `crates/limb-prove/src/bohm_loop.rs` (`GenIterF` erasing-safe Church-`iterF` K-cancellation via `Height.Stops`, `GenRB-1A`/`1B` rigid-branch recurrence, and general 1-way pure-β `lambda-I` `PairLoop` self-embedding closing `W_22`/`A L(A A) B`/`A L(A A) B B`; closes `[0, 500M)` LIDs `347369505` & `347369553` and `BLC 45` R1).
  - **Pure-β Closure-Interned Demand Normalization (`BDem`):** `lean/Theory/DemandNormCore.lean`, `lean/Theory/DemandNorm.lean`, and `crates/limb-prove/src/demand_norm.rs` (~60-byte compute-then-check demand normalization certificates `BDem <bits> <fuel>`; closes remaining hard normalizers including `open46#9` and `LID 710270649`).
  - **EndoClasses v3 (`BEndo` + `ClsTop`/`Const` Short-Circuit, `ClsInter`, `S^(2)`/`S^(3)`, Wide `150k` Tier):** Upgraded `lean/Theory/EndoClasses{Core,}.lean` and `crates/limb-prove/src/endo_classes{,_cert}.rs` (`prove_endo_wide_nodes` / `WIDE_CFGS`); closes `[0, 500M)` LIDs `451099473` & `451099617`, `[500M, 1B)` LIDs `893255481`, `980801577`, & `710270649`, and `17 / 18` previously uncertified `open45`/`open46` normalizers.
  - **Extended `Stack1` Deep CTL (`BCTL`, `d = 7/8`, `limit = 200k`, `pre 1..=2`):** Added `find_ctl_extended_nodes` / `find_ctl_extended` in `crates/limb-prove/src/ctl.rs` (zero new Lean code; closes `+11` `[0, 1B)` LIDs including 4 in `[0, 500M)`, `+2` `BLC 45`, and `+5` `BLC 46`).
  - **Unified `BlcVerifyExt.lean` / `BlcVerify.lean` & CLI Wiring:** Wired `BBL` (incl. `BW`/`BLI L` wrappers) and `BDem` into `BlcVerifyExt.lean`, `BlcVerify.lean` (28 BLC tags), `TreeCert`, `cmd_close_v12.rs`, and `cmd_prove_blc.rs` (parallelized per-term fallback certification guaranteeing 100% Lean cert coverage for all closed `open45` and `open46` normalizers).
- **Documentation (`docs/DEAD_ENDS.md` §3):** Documented the `273275001` Scale-3 trajectory (`M = 1.668 × 10^24` megas, `d = 4.026 × 10^30` verified shortcut depths, `FRESH = 537` stabilizing with `2,256/2,256` identical OutNodes, growing arity `11 → 11 → 19`) falsifying finite `SELF-COVER` and fixed-arity 1-parameter `W^[k]`.

### Changed
- **3-Tier `limb close` Speedups (`6.78×` Faster `--fast`, `1.61×` Faster Default):** Introduced `CloseMode::{Fast, Default, Deep}` in `cmd_close.rs`, `TreeProver::prove_fast_peel` in `tree.rs`, and `find_indexed_mark_fast[_nodes]` in `indexed_marks.rs`; cut `limb close --fast` from `58.33 s → 8.60 s` (closing `74 / 197` — matching `v1.1.0`'s `1,691.8 s` deep closure in `8.60 s`, `196.7×` faster!) and `limb close` default from `69.44 s → 43.22 s` while adding `+18` new Lean-verified closures (`114 / 197` closed).
- Bumped workspace, `limb-py`, `limb-blind` (`1.1.0 → 1.2.0-rc2`), and `pyproject.toml` (`1.2.0rc2`).

### Verified
- **`BLC 44` (`frontier44.csv`):** `13 / 14` rows closed in `18.35 s` → **`1` open (`273275001`)**, **`13 / 13` (`100 %`) verified live in Lean 4.37.0** (`7.36 s`, `EXIT=0`).
- **`BLC 45` (`open45.csv`, `61` open):** closed **`34 / 61` (`55.7 %`)** in `43.55 s` → **`27` open** (`31 → 27`), **`34 / 34` (`100 %`) verified live in Lean** (`0.63 s`, `EXIT=0`: `BEndo:12, B:5, BC:5, BIx:4, BHR:4, BCTL:2, BLI:1, BBL:1`).
- **`BLC 46` (`open46.csv`, `162` open):** closed **`100 / 162` (`61.7 %`)** in `197.96 s` → **`62` open** (`73 → 62`), **`100 / 100` (`100 %`) verified live in Lean** (`30.64 s`, `EXIT=0`: `BEndo:46, BIx:14, B:11, BC:9, BCTL:5, BP:4, BInd:3, BI:3, BHR:2, BW:1, BDem:1, BLI:1`).
- **First Billion `[0, 1B)` (`limb close` on `197` LIDs):**
  - Default (`43.22 s`): closed **`114 / 197` (`57.87 %`)** → **`[0, 100M): 0`**, **`[0, 200M): 0`**, **`[0, 500M): 24` (`32 → 24`)**, **`[0, 1B): 83` (`101 → 83`, `< 100`!, `99.9999917 %`)**, **`114 / 114` (`100 %`) verified live in Lean** (`8.12 s`, `EXIT=0`).
  - `--fast` (`8.60 s`): closed **`74 / 197` (`37.56 %`)** → `123` open (`[0, 500M): 36`), **`74 / 74` (`100 %`) verified live in Lean** (`0.18 s`, `EXIT=0`).
- **Lean 4.37.0 full audit (`scripts/audit_all_lean.ps1`):** `63 / 63` modules (`16` root + `47` Theory), `334 / 334` theorems (`117` root + `217` theory), `0` warnings, `0` forbidden keywords, standard axioms only (`30.5 s`); 49-module native `target/lean/limb_verify.exe` rebuilt.
- **Full quality gate (`scripts/fast_check.ps1`, `LIMB_REQUIRE_LEAN=1`):** `35/35` Python tests, `278/278` Rust tests (`273` workspace + `5` `limb-blind`), `fmt`/`clippy -D warnings`/`wasm32` clean, `0` floats in core crates, root `Cargo.lock` == `18` packages (`5` direct external core deps), `< 1,000` physical LOC on every file.

## [1.2.0-rc1] - 2026-12-19

### Added
- **Six New Pure-β Lean 4.37.0 Provers & Unified `BlcVerifyExt.lean` (`26` BLC Certificate Tags, `59 / 59` Lean Modules / `318 / 318` Theorems):**
  - **Isolated-Stack Pumps (`BIP`):** `lean/Theory/IsolatedPump.lean` + `crates/limb-prove/src/isolated_pump.rs` (hash-consed weak-head DAG pump certifier; closes BLC 44 Row 5 / LID `239162577` + 1B LIDs `789383673`, `956651505`).
  - **Explicit-`MTerm` Tau-Marks Calculus (`BTM`):** `lean/Theory/TauMarks.lean` + `crates/limb-prove/src/tau_marks.rs` (`mterm_sn`, `mstep_local_confluence`, `mterm_unique_nf`, composition-word cut-loop verifier; closes BLC 44 Row 12 / LID `262326393`).
  - **Universal Strong-CBV CEK HoleReturn (`BHR`):** `lean/Theory/HoleReturn.lean` + `crates/limb-prove/src/hole_return.rs` (hash-consed closure meet & coverage certifier; closes BLC 44 Rows 9 & 13 / LID `213555321`, 4 BLC 45 `BHR` targets, 9 `[0, 1B)` LIDs).
  - **Weak-Head WordMachines (`BWM`: `DC`/`FC`/`UP`/`TL`/`RS`/`RB`):** 8 Lean modules `lean/Theory/WordMachines*.lean` + `crates/limb-prove/src/word_machines/{mod,dc}.rs` (closes all 7 BLC 44 WordMachines rows + 3 `[0, 1B)` LIDs `274586193`, `358566945`, `358566993`).
  - **Symbolic ExponentStack Normalization (`BExp`):** `lean/Theory/ExponentStack.lean` + `crates/limb-prove/src/exponent_stack.rs` (closes BLC 44 Row 11 + 2 `[0, 1B)` LIDs).
  - **EndoClasses Normalization (`BEndo`):** `lean/Theory/EndoClasses{Core,}.lean` + `crates/limb-prove/src/endo_classes{,_cert}.rs` (`Lazy`/`Constant`/`Early` + Sink-Collapse + `E`/`F`/`E2` endomorphisms with pruned topological certificates; upgrades all 10 legacy v1.1.0 `iterate_classes` LIDs + 3 new Sink-Collapse `[0, 1B)` LIDs + 41 BLC 45/46 normalizers to live Lean-verified `BEndo` certs).
  - **Unified `lean/BlcVerifyExt.lean` & `crates/limb-cli/src/cmd_close_v12.rs`:** Wired all 6 new tags into `BlcVerify.lean` (including `BW`/`BLI L` wrappers and `BlcParallel.lean`), `TreeCert`/`TreeProver`, `limb prove --blc-file`, and `limb close`.

### Changed
- **24.4× Faster `limb close` & 37× Faster `indexed_marks::gfp`:** Reordered sub-ms provers ahead of `indexed_marks` & SAT in `tree.rs` (moving `ExponentStack`/`EndoClasses` to Stage 4.5 after exact-size compact tree grammar), compiled flat `EvOp` AST with `FxMap` + early-exit saturation in `indexed_marks/gfp.rs`, bounded CDCL conflict budgets in `synth_safe.rs`, upgraded `cmd_close_v11.rs` to Lean-certified `BEndo`, and added `cmd_close_v12.rs` before Stage-4 synthesis (`1,691.8 s → 69.44 s` default, `1,044.8 s → 58.33 s` `--fast`).

### Verified
- **`BLC 44` (`1,573,331,752` terms):** `frontier44.csv` closed **`12 / 13`** previously open (`13 / 14` rows in `17.23 s`, **`13 / 13` verified live in Lean 4.37.0** in `7.22 s`) → **`1` open (`273275001`, `99.99999994 %`)**.
- **`BLC 45` (`open45.csv`, `61` open):** closed **`30 / 61` (`49.2 %`)** in `29.85 s` → **`31` open** (`28 / 28` emitted certs verified live in Lean in `0.62 s`).
- **`BLC 46` (`open46.csv`, `162` open):** closed **`89 / 162` (`54.9 %`)** in `141.89 s` → **`73` open** (`73 / 73` emitted certs verified live in Lean in `28.66 s`).
- **First Billion `[0, 1B)` (`limb close` on `197` LIDs):** **`69.44 s`** (`24.36×` speedup) closing **`96 / 197` (`48.73 %`)** → **`[0, 100M): 0`**, **`[0, 200M): 0`**, **`[0, 500M): 32`**, **`[0, 1B): 101` (`99.9999899 %`)**, with **`96 / 96` (`100 %`)** closed LIDs verified live in Lean 4.37.0 (`EXIT=0`); `--fast` closes `70 / 197 → 127` in `58.33 s` (`70 / 70` verified live in Lean).
- **Lean 4.37.0 full audit (`scripts/audit_all_lean.ps1`):** `59 / 59` modules (`16` root + `43` Theory), `318 / 318` theorems, `0` warnings, `0` forbidden keywords, standard axioms only; 45-module native `target/lean/limb_verify.exe` built & linked.
- **Full quality gate (`scripts/fast_check.ps1`, `LIMB_REQUIRE_LEAN=1`):** `35/35` Python tests, `264/264` Rust tests (`259` workspace + `5` `limb-blind`), `clippy -D warnings` clean, `wasm32` clean (6 core crates + `limb-blind`), `0` floats in core crates, root `Cargo.lock` == `18` packages (`5` direct external core deps), `< 1,000` physical LOC on every file.

## [1.1.0] - 2026-12-17

### Added
- **0-Open Lean-Verified Closure of Exhaustive `BLC 4..=43` (`1,819,529,156` terms) & Exact `BB_λ(43)` (`docs/BLC43.md`):**
  - **Pure-β STLC strong normalization (`BT H` / `BT G`):** `lean/Theory/SimpleTypes.lean` (Kripke–Tait reducibility candidates `Red`/`CR1`–`CR3`, zero η, standard axioms only) + `crates/limb-prove/src/typed.rs` (homogeneous tower + general Church-annotated HM union-find). Inspired by **rain-1 / Astra 6.3** (Limb PR #1 & `rain-1/lambweh` note 32).
  - **Decorated Church numerals, Even-Block termination, & Iterate Classes (`BE`, `EvenBlock`, `IterateClasses`):** `lean/Theory/DecoratedChurch.lean` + `crates/limb-eval/src/grammar/even_blocks.rs` + `crates/limb-prove/src/iterate_classes.rs`, formally proving exact `BB_λ(43) = (M+56)·2^(M-1)-24 > 2^^^^4` (`EB_pre(1)`) and strictly separating it from the `BE post` runner-up. Credits **rain-1 / Astra 6.3** (`rain-1/lambweh` note 26 & `iterate_classes.py`) and **mxdys** (BusyBeaverWiki champion discovery).
  - **Non-erasing Lambda-I (`BLI` / `lambdai`):** `lean/Theory/LambdaI.lean` + `lean/Theory/NonErasing.lean` + `crates/limb-prove/src/lambda_i.rs` (`R`/`W`/`C`/`T` witnesses).
  - **CPS Krivine-Full CTL (`BCTL` / `ctl`) & Relay (`BRy` / `relay`):** `lean/Theory/Ctl.lean` + `lean/Theory/Relay.lean` + `crates/limb-prove/src/{ctl,relay}.rs`, plus dead-outer-λ / required-subterm `BW` peeling (`crates/limb-prove/src/peel.rs`).
- **BLC Census Speedups, Batch Prover, & Parallel Lean Verification:**
  - Exact dead-outer-λ (`M` at `bits-2` ↔ `λx. M` at `bits`) & beta-normal-form bijection skipping + streaming `write_blc_pool` in `limb-ait`, `limb ait extract-certs` subset extractor (`crates/limb-cli/src/cmd_extract_certs.rs`), `limb ait omega --census-json <file>` (`< 0.15 s` Omega certification from cached census JSON, UTF-8 BOM tolerant), `limb prove --blc-file` batch prover (`crates/limb-cli/src/cmd_prove_blc.rs`), Stage-5 v1.1.0 cascade in `limb close` (`crates/limb-cli/src/cmd_close_v11.rs`, reordered ahead of heavy Stage-4 CDCL/SAT synthesis), and multi-threaded `limb_verify blc --jobs N [--sorted]` (`lean/BlcParallel.lean`).
- **Build, Test, & Lean Toolchain Velocity:**
  - Added `[profile.fast-test]` (`opt-level = 2`, `lto = false`, `codegen-units = 16`, `incremental = true`) in `Cargo.toml` and `crates/limb-blind/Cargo.toml`, used by default in `scripts/fast_check.ps1` (`-Release` selects full LTO release builds), cutting workspace test compilation from `~3 min` to `~11 s`.
  - Parallelized `scripts/audit_all_lean.ps1`, `scripts/verify_lean.ps1`, and `scripts/verify_lean_theory.ps1` via dynamic Lean import-DAG scheduling (cross-platform Windows PowerShell 5.1 & Linux `pwsh`) with incremental freshness reuse (`-SkipUpToDate` / `-Force`, warm `verify_lean.ps1 -Theory` in `~1 s`).
  - Parallelized heavy Rust integration test loops with `rayon::par_iter()` (`indexed_marks_lean`, `norm_gfp_v08`, `tag_i_sat_lean`), reordered algebraic provers ahead of `synth_safe_deep` in `frontier_lean`, and gated the `120 s` stubborn-latency benchmark behind `#[ignore]`.

### Fixed
- Fixed quadratic `16×17` `TreeProver(deep=true)` re-entry inside `cmd_close_v11.rs` (`try_peel_lid`) by keeping `deep: false` on candidate subterm proves.
- Enforced `limits.steps` strictly in `crates/limb-blind` (`BlindSession::normalize_tree`) across multi-tick, nested PID calls, PEID wrappers, and general continuations (`outcome.steps <= limits.steps`, falling back transparently to `limb-eval` when the budget would be exceeded), and updated `scripts/switch_blind_deps.ps1` default `-BlindTag` to `v3.1.0` alongside `README.md` ecosystem versions (`Blind v3.1.0`, `Limb v1.1.0`, `Plim v0.6.0`).
- Removed hardcoded local corpus path from `crates/limb-prove/tests/wave3_ctl_relay_lean.rs`, replacing it with 12 embedded golden 1B CTL LIDs (incl. `[0, 200M)` holdout `192451257`) + golden 1B Relay LID `205275177` (full 197-LID scan moved to `#[ignore]` via optional `LIMB_SHARED_TARGET`).
- Widened `CensusReport::total_beta_steps(&self)` from `u64` to `u128` (with `JsonBuf::field_u128`) so 43-bit+ cumulative β-step totals never wrap `u64`.
- Omitted the huge `certs_text` JSON blob from stdout when both `--certs <path>` and `--json` are passed to `limb ait census`, emitting `certs_file` and `certs_count` metadata instead (preserving `certs_text` when `--certs` is not passed).

### Verified
- **`BLC 4..=43` (`1,819,529,156` terms):** **0 open** (`511.8 s`, `1,987.6 MB` peak RSS), exact `BB_λ(43) > 2^^^^4` (`EB_pre(1)`), **`6,689,927 / 6,689,927`** certs verified live in `24.9 s` (`limb_verify blc --jobs 8`); `extract-certs` matched `10/10` 43-bit divergent holdouts in `0.872 s`.
- **`BLC 44` (`1,573,331,752` terms):** closed `18 / 31` previously open (`4` norm + `14` div verified live in Lean in `0.061 s`) → **`13` open** (`99.9999992 %`).
- **First Billion `[0, 1B)` LID frontier (`limb close` default deep mode, `1,691.8 s`):** closed `74 / 197` (`37.56 %`: `ctl:48, ic:10, typed:6, lambdai:5, bw:4, relay:1`; all `64/64` certs verified live in Lean) → **`[0, 100M): 0`**, **`[0, 200M): 2 → 0` (100% closed!)**, **`[0, 500M): 66 → 41`**, **`[0, 1B): 197 → 123`** (`99.9999877 %`).
- **Chaitin's `Ω_λ(43)` (`Q0.128`, `534.5 s`):** `[0.12574552601, 0.12597933423]` (width `2.33808e-4`, `0` open).
- **Lean 4.37.0 kernel audit (`scripts/audit_all_lean.ps1`):** `44 / 44` modules, `283 / 283` theorems, `0` warnings, `0` `sorry`, standard axioms only.
- **Full quality gate (`scripts/fast_check.ps1`):** `35/35` Python tests, all workspace + `limb-blind` release Rust tests (`LIMB_REQUIRE_LEAN=1`), `wasm32` clean, `clippy -D warnings` clean, root `Cargo.lock` == `18` packages, `< 1000` LOC cap clean.

## [1.0.2] - 2026-12-17

### Fixed
- Made standalone Rust integration tests (`fuzz_workspace`, `golf_links_lean`, `fuzz_invariants`, `indexed_marks_lean`, `towers2_lean`, `tag_i_sat_lean`, `tree_blc_lean`) portable across Linux and Windows and able to skip live Lean subprocess calls cleanly when Lean / `target/lean/limb_verify` has not been built (fixing GitHub Actions `rust-python-wasm` on `ubuntu-latest`; set `LIMB_REQUIRE_LEAN=1` to enforce hard failure).
- Made `scripts/verify_lean.ps1` and `scripts/verify_lean_theory.ps1` cross-platform for Linux and Windows (`lean`/`leanc`/`limb_verify` naming, `[System.IO.Path]::PathSeparator`, `Join-Path`, `pwsh`).
- Updated default `-BlindTag` in `scripts/switch_blind_deps.ps1` to `v3.0.2` and replaced all remaining `4.36.0` comments in `crates/limb-prove/` with `4.37.0`.

## [1.0.1] - 2026-12-16

### Fixed
- Made `scripts/audit_all_lean.ps1` cross-platform for Linux (`ubuntu-latest` CI) and Windows (`lean` vs `lean.exe`, `[System.IO.Path]::PathSeparator`, `Join-Path`, normalized `/` module discovery).
- Removed remaining hardcoded local developer paths (`UltimoLamb`) from `crates/limb-prove/tests/{closure_lean,counter_marks_synth_lean,frontier_lean,tag_i_sat_lean}.rs`, falling back to optional `LIMB_SHARED_TARGET` / `LIMB_VERIFY_EXE` environment variables.
- Updated runtime verification banners and assertions in `lean/{Verify,BlcVerify,Links,Routes,Trap}.lean`, `scripts/verify_lean_parallel.ps1`, and Lean roundtrip tests from `Lean 4.36.0` to `Lean 4.37.0`.

## [1.0.0] - 2026-12-16

### Added
- Dual licenses (`LICENSE-MIT`, `LICENSE-APACHE`, `Copyright (c) 2026 David Beteta`) and GitHub Actions workflow (`.github/workflows/ci.yml`) running standalone Rust/`wasm32`/Python/LOC/`Cargo.lock` checks and full Lean 4.37.0 kernel audits.
- GitHub/PyPI packaging metadata across `Cargo.toml`, `crates/limb-py/Cargo.toml`, `crates/limb-blind/Cargo.toml`, and `pyproject.toml` (`name = "limb-tilc"`, `repository = "https://github.com/bVidDa/Limb"`).
- Offline/GitHub dependency tooling for opt-in `crates/limb-blind`: `crates/limb-blind/.cargo/config.toml.example` and `scripts/switch_blind_deps.ps1` (`-Mode local|github`).

### Changed
- Harmonized `limb-rpc-1` with `pimp-rpc-1`: renamed `unknown_method` -> `method_not_found`, added `project`/`repository`/`formats` fields to `version`, and added dual budget aliases (`max_steps`/`steps`, `max_nodes`/`nodes`, `max_work`/`work`) with the unified primary-`null` fallback rule.
- Domain-renamed `tests/test_py_v05.py` -> `tests/test_py_ait_golf.py`, split RPC unit tests to `crates/limb-cli/src/cmd_rpc_tests.rs`, derived CLI usage version from `CARGO_PKG_VERSION`, and made stubborn-latency test bounds CI-safe for 2-core runners.
- Rewrote `README.md` (`82` lines) with the shared three-repository ecosystem diagram (`Blind-TIPL`, `Limb-TILC`, `Pimp-PLIM`), consolidated `docs/HANDOFF.md` into `AGENTS.md`, and refreshed `docs/ARCHITECTURE.md`, `docs/BRIDGE_CONTRACT.md`, and `docs/BENCHMARKS.md` for `v1.0.0` / Lean 4.37.0.

### Verified
- Standalone clean clone without sibling `../Blind` builds and passes `cargo check --workspace`, `wasm32` (6 core crates), tests, and `oracle.py`; root `Cargo.lock` stays at `18` packages (`5` direct external core deps, `0` `Blind`/`serde`).
- Full gates: `224/224` Rust tests (`219` workspace + `5` `limb-blind`), `35/35` Python tests, `clippy -D warnings` clean, `37/37` Lean 4.37.0 modules / `219/219` theorems / `0` warnings / `0` `sorry`.

## [0.9.0] - 2026-12-16

### Added
- **Standalone opt-in `Blind` acceleration bridge (`crates/limb-blind`, excluded from root workspace):**
  - Recognizes canonical `Blind` PIDs compiled to pure-β Church CPS `limb_codec::Node` tapes (including `peid-to-lid` / `pid-to-lid` expressions) and accelerates single-tick and multi-tick evaluation via `blind_core::Pool::evaluate` (`BlindSession`, `EvalOutcome`, `CompiledPid`, `recognize_compiled_pid`, `try_eval_compiled_pid`).
  - Strict pure-β 2-binder Church numeral validation (rejects η-contracted `I = \x. x`, open terms, and non-numerals), projection-aware output materialization under `limits.nodes` and `BitBudget`, zero floats, `wasm32-unknown-unknown` clean, and transparent fallback to `limb_eval::Engine`.
  - Measured `examples/bench_blind.rs` speedups with 100% bit-for-bit parity against `limb-eval`: `$fib(T=20)` `6.41×`, `$fib(T=24)` `28.46×`, `$fib(T=28)` `30.55×`, `$fib(T=30)` `26.99×`, `$counter(T=500)` `172.43×`, `$mul(50, 50)` `4.05×`, `peid: add(mul(50,50), 123)` `2.56×`.
  - Conditional `fmt`, `clippy -D warnings`, `wasm32`, and `--release` parity test checks wired into `scripts/fast_check.ps1` when sibling `../Blind` is present.
- **Frozen Rust Layer-3 / `Plim` APIs:**
  - `limb_codec::dag_to_nodes(dag: &[DagTerm], context: u64, max_nodes: u64) -> Option<Vec<Node>>` (iterative, stack-safe, `wasm32`-clean, zero floats).
  - `limb_prove::tree::TreeProver` (`new`, `Default`, `prove`, `ARENA_RESET_CALLS = 2_048`) amortizing warm `Engine`, `Scratch`, curated `RouteArena`, and `Plan::catalog_default(3, 32)` with 1:1 parity against `prove_tree`.
  - `limb_index::golf::GolfResult::link_steps(&self) -> u64` counting exact β-steps across both sides of the 4-field `Links.lean` certificate.
- **Documentation:** added [`docs/DEAD_ENDS.md`](docs/DEAD_ENDS.md) recording the verified `Ω_λ < 129/1024` static/affine grammar wall and the root-workspace optional `blind-*` Cargo resolution wall; added `CHANGELOG.md`.

### Changed
- **Lean toolchain upgraded to `leanprover/lean4:v4.37.0`:** updated `lean/Trap.lean:256` and `lean/Theory/Intersections.lean:207` (`simp only` for Lean 4.37.0 `have`-elaboration). Full `scripts/audit_all_lean.ps1` passes `37/37` modules (`34.82 s`), `219/219` theorems, `0` warnings, standard axioms only.
- **`limb-cli` (`cmd_rpc.rs`):** refactored `RpcSession` to delegate to `limb_prove::tree::TreeProver` (`cmd_rpc.rs` reduced from `984` to `942` LOC) and added `"rank"` as an alias for `"lid"` (`Metric::Lid`) in `rpc_golf`.
- **Workspace packaging:** bumped version `0.8.0` -> `0.9.0` across workspace `Cargo.toml`, `crates/limb-py/Cargo.toml`, `pyproject.toml`, `python/limb/__init__.py`, `crates/limb-cli/src/main.rs`, and `tests/test_py_v05.py`; added `"crates/limb-blind"` to root `Cargo.toml` `exclude` while preserving root `Cargo.lock`'s exact 5 direct external core dependencies (`num-bigint`, `num-integer`, `num-traits`, `rayon`, `smallvec`).

### Fixed
- **Review hardening (`018a52a`):** preserved exact `SizeRank` ordering and unmaterialized symbolic size bounds (`bb_bits_bound`, `max_nf_bits_bound`) in `limb-ait`, `limb-eval`, `limb-cli`, and `limb-py`; enforced outward rounding on Omega decimal/binary string views; validated Solomonoff `4..=127` bit bounds; resolved individual LID proof lookup in `limb prove`; reused bounded prefixes in sequential `batch::counts` (`review_regressions` and `size_rank` tests added).

### Verified
- `scripts/fast_check.ps1`: `35/35` Python tests (`0.633 s`), `218/218` workspace Rust release tests (`+ 1` ignored) + `5/5` `limb-blind` parity tests = `223/223` Rust tests passed, `wasm32` clean (`6` core crates + `limb-blind`), `clippy -D warnings` clean, `< 1000` physical LOC cap clean.
- `scripts/audit_all_lean.ps1` (Lean `v4.37.0`): `37/37` modules, `219/219` theorems, `0` warnings.
- Cross-repo `Plim v0.3.0` (`cargo test --workspace` against `Limb v0.9.0`): `116/116` tests passed, `0` regressions.

## [0.8.0] - 2026-12-15
- Closed `0` open across exhaustive `BLC 4..=42` (`978,614,437` closed terms, `3,528,867` Lean-verified certs), `BBλ(41) > 2^(2^134)` and `BBλ(42) > 2^^^17`.
- Tightened exact `Q0.128` Chaitin's `Ω_λ` (`42b`) to `[0.12573846597, 0.12597943533]`, crossing the 12-bit (`515/4096`) and 19-bit (`65923/524288`) lower bounds in `OmegaVerify.lean`.
- Wired `Towers2.lean`, `peel_gfp`, 2-variable Tag `I` SAT synthesis, `EagerSmartDemand`, and pure-β `NeutralWrap` to reach `0` open in `[0, 100M)`, `2` open in `[0, 200M)`, `66` open in `[0, 500M)`, and `197` open in `[0, 1B)`.

## [0.7.0] - 2026-12-14
- Achieved first `0`-open closure of `[0, 100M)` and `BLC 4..=40`, pentational `BBλ(40) > 2^^^17`, `IndexedMarks.lean`, CDCL Tag-P SAT, `SelfIter.lean`, and 4-module `OmegaVerify`.

## [0.6.0] - 2026-12-14
- Added `OmegaVerify.lean`, `IndSchemes.lean`, `CounterMarks.lean`, `BlcVerify` (`BU`/`BNR`/`BI`), and `0`-open `BLC 4..=39`.

## [0.5.0] - 2026-12-13
- Launched Layer-3 SDK (`limb-py` 68 symbols, `limb rpc` `limb-rpc-1`, pure-β `PRELUDE_LAM`), arbitrary-term `prove_tree`, `limb-counter-ir-1`, `2.89×` faster CSR prover, and 100% Lean audit harness.
