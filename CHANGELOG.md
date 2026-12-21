# Changelog

All notable changes to `Limb-TILC` (`github.com/bVidDa/Limb`) are documented in this file.

## [1.2.2] - 2026-12-21

### Summary
Capstone **`BBL(44–46)` & `[0, 1B)` handoff release**, paired with **`Blind-TIPL v3.2.1`** and **`Pimp-PLIM v0.8.1`**:
- **Self-Contained Frontier Handoff Package (`data/frontiers/`):** Frozen and cross-verified the exact **`95` unique open terms** remaining from `v1.2.1` — [`blc44_open.txt`](data/frontiers/blc44_open.txt) (`1`), [`blc45_open.txt`](data/frontiers/blc45_open.txt) (`14`), [`blc46_open.txt`](data/frontiers/blc46_open.txt) (`30`), [`lid_1b_open.txt`](data/frontiers/lid_1b_open.txt) (`63`), and deduplicated [`open_95_catalogue.csv`](data/frontiers/open_95_catalogue.csv) (`lid,blc_bits,blc,in_blc44,in_blc45,in_blc46,in_1b,de_bruijn`).
- **Capstone Scientific Docs (`docs/FRONTIER_44_46.md`, `docs/HOLDOUT_44.md`, `docs/DEAD_ENDS.md`):** Added the unified handoff dossier for `BLC 44–46` and `[0, 1B)`; documented Codex 1 Rounds 12–16 (Lean implication ladder `NF(M) ⇒ NF(121) ⇒ NF(159) ⇒ NF(125)`, live `gal_demand` `VERIFY_NF=true` cliff with `125.blc` `NORM` at `229.7M` vs `159.blc` `LIMIT 500M`, unconditional `Bridge16.innerNF`, and `Bad16`/`Audit12` obstructions).
- **Hygiene & Ecosystem Alignment:** Replaced 6 stale `v1.2.1-rc2` source comments with `v1.2.1`; updated `scripts/switch_blind_deps.ps1` default to `v3.2.1`; aligned `README.md` ecosystem diagram with `Blind-TIPL v3.2.1` and `Pimp-PLIM v0.8.1`; bumped workspace crates, `crates/limb-py`, `crates/limb-blind`, `pyproject.toml`, `python/limb/__init__.py`, `tests/test_py_ait_golf.py`, and `docs/BRIDGE_CONTRACT.md` to `1.2.2`.

## [1.2.1] - 2026-12-21

### Summary
Finalizes **`Limb-TILC v1.2.1`** for joint release with **`Blind-TIPL v3.2.0`** (unchanged) and **`Pimp-PLIM v0.8.0`**, rolling up `v1.2.1-rc1` and `v1.2.1-rc2`:
- **`81 / 81` Lean 4.37.0 modules (`16` root + `65` `Theory/*`), `382 / 382` audited theorems, `40` BLC certificate tags** (`+13` Lean modules / `+9` BLC tags over `v1.2.0`: `BKP`, `BEta`, `BCL S4C/D/E`, `BEndo` v4, `BDN`, `BKAlg`, `BKS`, `BAR`, `BPDS`, `BKC`, `BLIP`).
- **Frontiers (100% live `limb_verify.exe` audited):** `[0, 100M)` = `0` open, `[0, 200M)` = `0` open, `[0, 500M)` = `22` open, `[0, 1B)` = `63` open (`134/197` in `78.53 s`, `--fast` `81/197` in `8.91 s`), `BLC 44` = `1` open (`273275001`), `BLC 45` = `14` open (`47/61`), `BLC 46` = `30` open (`132/162`) — **`105 → 95` unique open** vs `v1.2.1-rc1` (`128 → 95` vs `v1.2.0`).
- **Packaging & Docs:** Bumped workspace crates, `crates/limb-py`, `crates/limb-blind`, `pyproject.toml`, `python/limb/__init__.py`, `tests/test_py_ait_golf.py`, and `docs/BRIDGE_CONTRACT.md` to `1.2.1`; aligned `README.md` ecosystem diagram with `Pimp-PLIM v0.8.0` (`27` Lean) and `Blind-TIPL v3.2.0`.

## [1.2.1-rc2] - 2026-12-20

### Added
- **Eight New Lean 4.37.0 Theory Modules (`73 → 81` Modules, `365 → 382` Theorems, `33 → 40` BLC Tags):**
  - **`DagNorm` (`BDN`, `lean/Theory/DagNorm.lean`, `crates/limb-prove/src/dag_norm.rs`):** Hash-consed DAG normal-form witnesses for sharing-heavy normalizers (verified up to `B^256`, `21k` DAG nodes for a `3·2^256`-node unshared normal form); `certify_normal` fallback in `limb prove --blc-file`.
  - **`KAlgebraNorm` (`BKAlg`, `lean/Theory/KAlgebraNorm.lean`, `crates/limb-prove/src/k_algebra.rs`):** Generalized `(mode, g, p, q, r)` affine `K`-algebra DAG verifier; closes `LID 558284841` (`K^98171 W`, `484` nodes, `667` steps) in `0.34 ms` synthesis + `< 3 s` kernel check.
  - **`KrivineParamSteps` (`BKS`, `lean/Theory/KrivineParamSteps{Core,}.lean`, `crates/limb-prove/src/krivine_steps/*`):** Step-indexed Krivine loop lemmas (`WMode`/`KMode`); closes `546503145`, `2153055849`, `8839717953`, `8839718001`.
  - **`AppRepPeel` (`BAR`, `lean/Theory/AppRepPeel.lean`, `crates/limb-prove/src/app_rep_peel.rs`):** Repeated-application peel (`6181530345`).
  - **`KrivinePds` (`BPDS`, `lean/Theory/KrivinePds.lean`, `crates/limb-prove/src/krivine_pds.rs`):** Krivine pushdown-system closure certificate with `O(log n)` binary radix-trie maps (`281875257`, `3.0 s` kernel `checkPDS_sound rfl`).
  - **`KConveyor` (`BKC`, `lean/Theory/KConveyor.lean`, `crates/limb-prove/src/k_conveyor.rs`):** `K`-conveyor divergence (`685355049`).
  - **`NonErasingPeel` (`BLIP P/N`, `lean/Theory/NonErasingPeel.lean`, `crates/limb-prove/src/non_erasing_peel.rs`):** Parametric parity (`P`, `676574565`) and nesting (`N`, `826817337`) λI peels.
- **Reachable-λI wrappers:** `verifyLambdaITerm` accepts `P <steps> <tag> ...` and `verifyHoleReturnTerm` accepts `<steps>@<pre>` (all prior theorems unchanged).

### Changed
- **Fused Stage 6d/6e (`crates/limb-cli/src/cmd_close_v121.rs`):** One per-term `par_iter()` runs fast engines (`BKAlg`, `BAR`, `BPDS`, `BLIP`, `BKC`, `BCL S4C–E`, `BKP`, `BIx`) before deep-only `PreTrap` and, last, `BKS`; `limb close` default `274.97 s → 78.53 s`.
- **Duplicate prover calls removed:** `cmd_prove_blc.rs` no longer re-runs `eta_postpone` (and full `bohm_loop` on `--deep`) already tried by `TreeProver`; `cmd_close_v12.rs` uses `find_pretrap_deep_only_nodes` and `find_hole_return_nodes_deep_only` after fast misses; Stage 4 skips the redundant `indexed_marks` pass outside `--fast`.
- **CPU fixes:** `KrivineParam`, `PreTrap`, `HoleReturn`, and `IndexedMarks` speedups; deterministic `gfp.rs` trace order (fixes a `BIx` hash-order flake); `BKS` miss budgets capped (worst miss `33.6 s → 0.43 s` on `787128633`).
- `limb prove --blc-file --deep` runs all 6 new closing engines; `TreeCert::{DagNorm, KrivineSteps, AppRepPeel, KrivinePds, KConveyor, NonErasingPeel, KAlgebra}` + `format_blc` arms; new modules exported from `limb-prove/src/lib.rs` (tests use `limb_prove::*` instead of `#[path]`).
- `scripts/audit_all_lean.ps1` tolerates Lean's line-wrapped `#print axioms` output.
- Bumped workspace crates, `crates/limb-py`, `crates/limb-blind`, `python/limb/__init__.py`, and `tests/test_py_ait_golf.py` to `1.2.1-rc2` (`pyproject.toml` to `1.2.1rc2`) and rebuilt `python/limb/_native.pyd`.

### Verified
- **`BLC 44` (`frontier44.csv`, `--deep`):** **`1` open (`273275001`)** in `18.10 s`, **`13 / 13` Lean `EXIT=0`** (`7.18 s`).
- **`BLC 45` (`open45.csv`, `--deep`):** **`16 → 14` open** (`47 / 61` closed in `51.55 s`), **`47 / 47` Lean `EXIT=0`** (`0.66 s`).
- **`BLC 46` (`open46.csv`, `--deep`):** **`35 → 30` open** (`132 / 162` closed in `133.94 s`), **`132 / 132` Lean `EXIT=0`** (`29.30 s`).
- **First Billion `[0, 1B)` (`limb close` on `197` LIDs):** Default (`78.53 s`) closed **`134 / 197` (`68.02 %`)** → **`[0, 100M): 0`**, **`[0, 200M): 0`**, **`[0, 500M): 22`**, **`[0, 1B): 63` (`69 → 63`, `99.9999937 %`)**, **`134 / 134` Lean `EXIT=0`**; `--fast` (`8.91 s`) closed **`81 / 197` (`81 / 81` Lean `EXIT=0`)**.
- **Lean 4.37.0 full audit (`scripts/audit_all_lean.ps1`):** `81 / 81` modules (`16` root + `65` Theory), `382 / 382` theorems (`118` root + `264` theory), `0` warnings, `0` forbidden keywords, standard axioms only (`31.8 s`); native `target/lean/limb_verify.exe` relinked with all 8 new modules.
- **Full quality gate (`scripts/fast_check.ps1`):** `35/35` Python tests (`0.55 s`), `312/312` Rust tests (`307` workspace + `5` `limb-blind`), `fmt`/`clippy -D warnings`/`wasm32` clean, `0` floats in core crates + `limb-blind`, root `Cargo.lock` == `18` packages (`5` direct external core deps), `< 1,000` physical LOC on every file.

## [1.2.1-rc1] - 2026-12-20

### Added
- **Zero-Lean-Diff Upgrades (`+11` Unique Frontier Closures):**
  - **`PreTrap v2` (`crates/limb-prove/src/pretrap/{mod,enc}.rs`):** Raised `MAX_M` from `6` to `9` (`u16` bitmasks, 4-bit env packing), added full erasing `λK` SAT encoding (`erasing = true`), lossless `S_{m-1}` symmetry breaking, topological partial-order restriction, and shared-memo / `MAX_CL_LITS` guards (`BPT` closes `+8` unique survivors across `[0, 1B)` and `BLC 46`, incl. `[0, 500M)` holdout `425051745`).
  - **`PeelGfp-256` (`crates/limb-prove/src/indexed_marks/peel_gfp/{mod,seed}.rs`):** Upgraded finite bitset width to `[u64; 4]` (`256` states, `MAX_K = 3..5`) with call-by-need seeding, compiled `PNode` arena, and zero-alloc `ev_fast`, emitting standard `BIx I` certificates (`+3` unique survivors: `832541769`, `902712393`, `1700714457`).
- **Five New Lean 4.37.0 Theory Modules (`68 → 73` Modules, `345 → 365` Theorems, `31 → 33` BLC Tags):**
  - **`EndoClasses v4` (`lean/Theory/EndoClasses{Core,}.lean`, `crates/limb-prove/src/endo_classes_union.rs`):** Added `ClsUnion` (`|`, `nu`/`ul`/`ur`/`ue`/`aul`/`aur`), `IterCycle` orbit detection (`k ≤ 8`), and `D <k>` `iterDev` prefix dispatch (`BEndo` closes `BLC 46` normalizers `3703063497` & `3703063689` in `< 1 ms`).
  - **Pure-β Barendregt $\eta$-Postponement (`BEta`, `lean/Theory/EtaPostpone.lean`, `crates/limb-prove/src/eta_postpone.rs`):** Strictly divergence-only (`¬ HasNormalForm t`) pure-$\beta$ postponement (`ParEtas`, `verifyEtaPrefix_div`, `pre_k = 0..=4`) wired into `BlcVerifyExt.lean`/`BlcVerify.lean` (`0` $\eta$-conversion in `eval`/`normalize`/`golf`; closes `BLC 46` `38567830545` + 1 bonus `BEta` hit).
  - **General $\lambda I$ Lower-Bound Infrastructure (`lean/Theory/BetaLength.lean`, `lean/Theory/NormalOrder.lean`):** Generalized arity-`m` (`m > 0`) `spare`/`markedGain`/`chainGain` and Church–Klop $\lambda I$ strong-normal-order `maximal` theorem.
  - **Parametric Stack-Polymorphic Krivine Return (`BKP`, `lean/Theory/KrivineParam.lean`, `crates/limb-prove/src/krivine_param/{mod,cert,eval,unify,synth}.rs`):** Full `λK`+`λI` `KMove`/`Rep`/`TVar` inductive lemma engine with independent Rust verifier gating (`+6` unique closures across `[0, 1B)`, `BLC 45`, and `BLC 46`).
  - **Exponential Inductive Peel (`BCL S4C/S4D/S4E`, `lean/Theory/CounterLoopIndPeel.lean`, `crates/limb-prove/src/counter_loop/ind_peel.rs`):** `AuxInd` (`S4C`), `KCancelInd` (`S4D`), and `OrdIdInd` (`S4E`) complement to `CounterLoop` (`+3` unique closures across `BLC 45` & `BLC 46`).
- **Holdout 44 Erratum & Lower-Bound Summary (`docs/HOLDOUT_44.md`):** Clarified Codex 1's verified finding `H (H J) ≠_β V = H (H A)` at depth 2 and documented the Lean-verified `D > 9.21 × 10^66004` strong-normal-order bound and `NF(V) ⇔ NF(K)` reduction.

### Changed
- Wired `TreeCert::{KrivineParam, CounterLoopIndPeel, EtaPostpone}`, `TreeProver`, `cmd_close_v12.rs`, and `cmd_prove_blc.rs` while keeping `tree.rs` (`988` LOC) and `cmd_close.rs` (`978` LOC) strictly `< 1,000` LOC.
- Bumped workspace crates, `crates/limb-py`, `crates/limb-blind`, `python/limb/__init__.py`, and `tests/test_py_ait_golf.py` to `1.2.1-rc1` (`pyproject.toml` to `1.2.1rc1`) and rebuilt `python/limb/_native.pyd`.

### Verified
- **`BLC 44` (`frontier44.csv`, `--deep`):** **`1` open (`273275001`)** in `21.93 s`, **`13 / 13` Lean `EXIT=0`** (`7.19 s`).
- **`BLC 45` (`open45.csv`, `--deep`):** **`20 → 16` open** (`45 / 61` closed in `73.58 s`), **`45 / 45` Lean `EXIT=0`** (`0.66 s`).
- **`BLC 46` (`open46.csv`, `--deep`):** **`48 → 35` open** (`127 / 162` closed in `267.86 s`), **`127 / 127` Lean `EXIT=0`** (`31.10 s`).
- **First Billion `[0, 1B)` (`limb close` on `197` LIDs):** Default (`274.97 s`) closed **`128 / 197` (`64.97 %`)** → **`[0, 100M): 0`**, **`[0, 200M): 0`**, **`[0, 500M): 23` (`24 → 23`)**, **`[0, 1B): 69` (`77 → 69`, `99.9999931 %`)**, **`128 / 128` Lean `EXIT=0`** (`8.14 s`); `--fast` (`8.78 s`) closed **`81 / 197` (`81 / 81` Lean `EXIT=0` in `0.20 s`)**.
- **Lean 4.37.0 full audit (`scripts/audit_all_lean.ps1`):** `73 / 73` modules (`16` root + `57` Theory), `365 / 365` theorems (`118` root + `247` theory), `0` warnings, `0` forbidden keywords, standard axioms only (`30.7 s`); 61-module native `target/lean/limb_verify.exe` rebuilt.
- **Full quality gate (`scripts/fast_check.ps1`):** `35/35` Python tests, `300/300` Rust tests (`295` workspace + `5` `limb-blind`), `fmt`/`clippy -D warnings`/`wasm32` clean, `0` floats in core crates, root `Cargo.lock` == `18` packages (`5` direct external core deps), `< 1,000` physical LOC on every file.

## [1.2.0] - 2026-12-20

### Added
- **Ten Pure-β Lean 4.37.0 Prover Families & Extensions (`31` BLC Certificate Tags, `68 / 68` Lean Modules / `345 / 345` Theorems):**
  - **Isolated-Stack Pumps (`BIP`):** `lean/Theory/IsolatedPump.lean` + `crates/limb-prove/src/isolated_pump.rs` (hash-consed weak-head DAG pump certifier; closes `BLC 44` Row 5 / `LID 239162577` + 1B LIDs `789383673`, `956651505`).
  - **Explicit-`MTerm` Tau-Marks Calculus (`BTM`):** `lean/Theory/TauMarks.lean` + `crates/limb-prove/src/tau_marks.rs` (`mterm_sn`, `mstep_local_confluence`, `mterm_unique_nf`, composition-word cut-loop verifier; closes `BLC 44` Row 12 / `LID 262326393`).
  - **Universal Strong-CBV CEK HoleReturn (`BHR`):** `lean/Theory/HoleReturn.lean` + `crates/limb-prove/src/hole_return.rs` (hash-consed closure meet & coverage certifier; closes `BLC 44` Rows 9 & 13 / `LID 213555321`, 4 `BLC 45` targets, and `[0, 1B)` LIDs).
  - **Weak-Head WordMachines (`BWM`: `DC`/`FC`/`UP`/`TL`/`RS`/`RB`):** 8 Lean modules `lean/Theory/WordMachines*.lean` + `crates/limb-prove/src/word_machines/{mod,dc}.rs` (closes all 7 `BLC 44` WordMachines rows + 3 `[0, 1B)` LIDs `274586193`, `358566945`, `358566993`).
  - **Symbolic ExponentStack Normalization (`BExp`):** `lean/Theory/ExponentStack.lean` + `crates/limb-prove/src/exponent_stack.rs` (closes `BLC 44` Row 11 + 2 `[0, 1B)` LIDs).
  - **EndoClasses v3 Normalization (`BEndo`):** `lean/Theory/EndoClasses{Core,}.lean` + `crates/limb-prove/src/endo_classes{,_cert}.rs` (`Lazy`/`Constant`/`Early` + Sink-Collapse + `ClsTop`/`Const` short-circuit, `ClsInter`, `S^(2)`/`S^(3)`, `150k` wide tier; upgrades all 10 legacy `v1.1.0` `iterate_classes` LIDs and closes 46+ `BLC 46` / 12 `BLC 45` normalizers).
  - **Pure-β `BohmLoop` (`BBL`: `IF`/`IF2`/`RB1A`/`RB1B`/`PL`/`MPL`):** `lean/Theory/BohmLoop{Weak,,Multi}.lean` + `crates/limb-prove/src/bohm_loop{,_multi}.rs` (erasing-safe Church `iterF`/`GenIterF2`, rigid-branch recurrence, and 1-way pure-β multi-hole `PairLoop(K)` closing `LID 545200425`/`B46_55`, `W_67`, `A L(L(m) m) B`, `347369505`, `347369553`, `977225505`, `977225553`).
  - **Pure-β Closure-Interned Demand Normalization (`BDem`):** `lean/Theory/DemandNorm{Core,}.lean` + `crates/limb-prove/src/demand_norm.rs` (~60-byte compute-then-check demand normalization certificates; closes `open46#9` and `LID 710270649`).
  - **Finite-Preorder Semantic Traps (`BPT` / `PreTrap`):** `lean/Theory/PreTrap.lean` + `crates/limb-prove/src/pretrap.rs` (finite preordered applicative models `m ≤ 9` SAT-synthesized on `cdcl::Sat` with independent `u8`-bitmask verification; closes `H_nf H_nf`, `T_AA`, `[0, 1B)` LID `523137321` + 1 extra 1B LID, `BLC 45` `o45#8/15/16`, `BLC 46` `o46#11/28/32/57`).
  - **General Parametric Unary Counter Loops (`BCL`: `S1` + `S2`):** `lean/Theory/CounterLoop{Core,}.lean` + `crates/limb-prove/src/counter_loop/{mod,s2}.rs` (1-stack `S1` & multi-phase 2-stack symmetric-peel `S2` over `W^(k*n+d) base`; closes `[0, 1B)` LIDs `699505641` & `905624505`, 4 `BLC 45`, and 9 `BLC 46` targets incl. `B46_21` via `BW ... BCL S2`).
  - **Girard–Tait System F / $F_\omega$ Normalization (`BSF`):** `lean/Theory/SystemF.lean` + `crates/limb-prove/src/system_f/{mod,synth}.rs` (Reducibility Candidates `CR` over `Prop` with higher kinds certifying pure-β strong normalization incl. `Fc2_Fc2_36b`, `Fc2_40b`, and `LID 421127865`).
  - **Extended `Stack1` Deep CTL (`BCTL`, `d = 7/8`, `limit = 200k`, `pre 1..=2`):** `find_ctl_extended[_nodes]` in `crates/limb-prove/src/ctl.rs` (zero new Lean code; closes `+11` `[0, 1B)` LIDs, `+2` `BLC 45`, and `+5` `BLC 46`).
  - **Unified `lean/BlcVerifyExt.lean` & `crates/limb-cli/src/cmd_close_v12.rs`:** Wired all new tags (incl. `BW`/`BLI L` wrappers and `BlcParallel.lean`) into `BlcVerify.lean` (`31` BLC tags), `TreeProver`/`TreeCert`, `limb prove --blc-file`, and `limb close`.
- **Documentation (`docs/HOLDOUT_44.md`, refreshed `README.md`, `docs/ARCHITECTURE.md`, `docs/BENCHMARKS.md`, `docs/BRIDGE_CONTRACT.md`, `docs/DEAD_ENDS.md`):** Added complete dossier on sole `BLC 44` open term `LID 273275001` (`4.832 × 10^28` megas / `L60`) and aligned ecosystem docs/diagram with **`Blind-TIPL v3.2.0`** and **`Pimp-PLIM v0.7.0`**.

### Changed
- **38.6× Faster Default / 117.7× Faster `--fast` `limb close` & 37× Faster `indexed_marks::gfp`:** Reordered sub-ms provers ahead of heavy Stage-4 CDCL/SAT synthesis, added `CloseMode::{Fast, Default, Deep}` + `TreeProver::prove_fast_peel` + `find_indexed_mark_fast[_nodes]`, and compiled flat `EvOp` AST with `FxMap` + early-exit saturation (`1,691.8 s → 43.81 s` default, `1,044.8 s → 8.88 s` `--fast`).
- Updated `scripts/switch_blind_deps.ps1` default `-BlindTag` to **`v3.2.0`** and aligned `docs/BRIDGE_CONTRACT.md`, `Cargo.toml`, `crates/limb-py/Cargo.toml`, `crates/limb-blind/Cargo.toml`, `pyproject.toml`, and `python/limb/__init__.py` to **`1.2.0`**.

### Fixed
- Fixed `TreeProver` `BW` guard in `crates/limb-prove/src/tree.rs` (`if pre_paths.is_empty() && req_path == "r"`), closing `B46_28` via `BW + BIx`.
- Added `OmegaCore` to `scripts/verify_lean.ps1` native linker list for `Theory/PreTrap` (`55`-module native `target/lean/limb_verify.exe`).

### Verified
- **`BLC 44` (`1,573,331,752` terms, `frontier44.csv`):** `13 / 14` rows closed in `18.81 s` → **`1` open (`273275001`, `99.99999994 %`)**, **`13 / 13` (`100 %`) verified live in Lean 4.37.0** (`7.28 s`, `EXIT=0`).
- **`BLC 45` (`open45.csv`, `61` open):** closed **`41 / 61` (`67.2 %`)** in `43.05 s` → **`20` open**, **`41 / 41` (`100 %`) verified live in Lean** (`0.67 s`, `EXIT=0`).
- **`BLC 46` (`open46.csv`, `162` open):** closed **`114 / 162` (`70.4 %`)** in `191.45 s` → **`48` open**, **`114 / 114` (`100 %`) verified live in Lean** (`29.83 s`, `EXIT=0`).
- **First Billion `[0, 1B)` (`limb close` on `197` LIDs):** Default (`43.81 s`) closed **`120 / 197` (`60.91 %`)** → **`[0, 100M): 0`**, **`[0, 200M): 0`**, **`[0, 500M): 24`**, **`[0, 1B): 77` (`99.9999923 %`)**, **`120 / 120` verified live in Lean** (`8.14 s`); `--fast` (`8.88 s`) closed **`80 / 197` (`80 / 80` Lean in `0.19 s`)**.
- **Lean 4.37.0 full audit (`scripts/audit_all_lean.ps1`):** `68 / 68` modules (`16` root + `52` Theory), `345 / 345` theorems (`117` root + `228` theory), `0` warnings, `0` forbidden keywords, standard axioms only (`30.6 s`); 55-module native `target/lean/limb_verify.exe` rebuilt.
- **Full quality gate (`scripts/fast_check.ps1`):** `35/35` Python tests, `290/290` Rust tests (`285` workspace + `5` `limb-blind` vs `Blind v3.2.0`), `fmt`/`clippy -D warnings`/`wasm32` clean, `0` floats in core crates, root `Cargo.lock` == `18` packages (`5` direct external core deps), `< 1,000` physical LOC on every file.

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
