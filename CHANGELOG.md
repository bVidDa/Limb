# Changelog

All notable changes to `Limb-TILC` (`github.com/bVidDa/Limb`) are documented in this file.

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
