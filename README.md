# Limb-TILC (`v1.2.1-rc1`)

`Limb-TILC` (repository: [`github.com/bVidDa/Limb`](https://github.com/bVidDa/Limb), Python package: `limb-tilc`) is a pure-$\beta$ untyped $\lambda$-calculus engine without $\eta$-conversion. It defines the exact bijection `nuevo-lambda` ($\mathbb{N} \leftrightarrow \Lambda_{\text{closed}}$) alongside Tromp's Binary Lambda Calculus (BLC), compiles normal-order reductions into exact affine progressions $a + b q \to_\beta c + e q$, and certifies termination, divergence, and Algorithmic Information Theory (AIT) bounds in Lean 4.37.0 with zero floating-point arithmetic in core crates.

## Verified Results (`v1.2.1-rc1`)

| Benchmark / Theorem | Result | Reproducible Command | Formal Verification |
|---|---|---|---|
| **BLC exhaustive census (`4..=44` bits)** | `4..=43`: `1,819,529,156` closed (**`0` open**); `BLC 44`: `1,573,331,752` terms → **`1` open** (`99.99999994 %`, sole holdout [`LID 273275001`](docs/HOLDOUT_44.md)); exact `BBλ(43) = (M+56)·2^(M-1)-24 > 2^^^^4` | `limb ait census 4 43 --certs target\blc43.certs` | `6,689,927` `BLC 43` certs verified live in `24.9 s` (`limb_verify blc --jobs 8`) + `13/13` `BLC 44` frontier certs (`7.19 s`) + [`docs/BLC43.md`](docs/BLC43.md) + [`docs/HOLDOUT_44.md`](docs/HOLDOUT_44.md) |
| **BLC 45 & BLC 46 frontiers** | `BLC 45`: **`61 → 16` open** (`45/61` closed in `73.58 s`, **`45/45` Lean** in `0.66 s`); `BLC 46`: **`162 → 35` open** (`127/162` closed in `267.86 s`, **`127/127` Lean** in `31.10 s`) | `limb prove --blc-file <open.csv> --deep --certs target\certs.txt` | [`lean/BlcVerify.lean`](lean/BlcVerify.lean) + [`lean/BlcVerifyExt.lean`](lean/BlcVerifyExt.lean) (`33` BLC tags, `100 %` live Lean) |
| **First Billion `[0, 1B)` LID frontier** | `[0, 200M)`: **`0` open**; `[0, 500M)`: **`23` open**; `[0, 1B)`: **`69` open** (`99.9999931 %`, `128/197` closed in `274.97 s`, **`128/128` Lean** in `8.14 s`; `--fast`: `81/197` in `8.78 s`, **`81/81` Lean**) | `limb close <open.txt> --out-dir target\close` | [`lean/Verify.lean`](lean/Verify.lean) + `limb_verify.exe` ([`lean/Audit.lean`](lean/Audit.lean)) |
| **Chaitin's $\Omega_\lambda$ (`max_bits = 43`, `Q0.128`)** | Exact zero-float interval **`[0.12574552601, 0.12597933423]`** (width `2.33808e-4`, **`0` open**); proves $\Omega_\lambda > 515/4096$ (`12`-bit) and $> 65923/524288$ (`19`-bit) | `limb ait omega --max-bits 43` | 4-module [`lean/OmegaVerify.lean`](lean/OmegaVerify.lean) (exact `K_closed` to 1 ULP) |
| **Strong normal-order evaluation** | `14.51 ms` min / `14.95 ms` median on `1,197` `strong-reduction-tests` cases (`9.3×` faster than `blam`, `5.0×` faster than `tromp/AIT`) | `limb bench --corpus <path>` | Differential parity against [`python/limb/oracle.py`](python/limb/oracle.py) |
| **Lean 4.37.0 kernel audit** | **`73 / 73` modules** (`16` root + `57` `Theory/*`), **`365 / 365` theorems**, `33` BLC tags, `0` warnings, `0` `sorry`, standard axioms `[propext, Classical.choice, Quot.sound]` only | `scripts\audit_all_lean.ps1` | [`lean/Audit.lean`](lean/Audit.lean) |

## Ecosystem

```text
┌─────────────────────────────────────────────────────────────────────────┐
│  Pimp-PLIM  (v0.7.0) — Unified .xd language & dual-engine compiler      │
│  github.com/bVidDa/Plim · EID / FID / PEID / PFID · pimp-rpc-1 (9 ops)  │
│  FastDag · 10M certified census · 8-target prove · FRACTRAN · 19 Lean   │
└───────────────────┬─────────────────────────────────┬───────────────────┘
                    │ depends on                      │ depends on
                    ▼                                 ▼
┌────────────────────────────────────┐  ┌─────────────────────────────────┐
│  Blind-TIPL  (v3.2.0)              │  │  Limb-TILC  (v1.2.1-rc1)        │
│  github.com/bVidDa/Blind           │  │  github.com/bVidDa/Limb         │
│  Bijective counter machines (PID)  │  │  Bijective pure-β λ-calc (LID)  │
│  PhaseAtlas · 24 ProofAxioms       │  │  BLC 4..=46 · 33 BLC tags       │
│  FRACTRAN/ITS · MCP · WASM · Lean 4│  │  limb-rpc-1 · 5 deps · 73 Lean  │
└────────────────────────────────────┘  └────────────────┬────────────────┘
                                                         │ opt-in crate
                                                         │ (crates/limb-blind)
                                                         └─► Blind-TIPL
```

The 6 core crates (`limb-codec`, `limb-arith`, `limb-eval`, `limb-prove`, `limb-index`, `limb-ait`) are `wasm32-unknown-unknown` clean and depend on exactly 5 external crates (`num-bigint`, `num-integer`, `num-traits`, `rayon`, `smallvec`), with zero dependency on `Blind` or `Plim`. The optional bridge crate [`crates/limb-blind`](crates/limb-blind) is excluded from the root workspace so standalone clones of `Limb` build without sibling repositories.

## Quickstart

```powershell
# 1. Standalone quality gate (Python oracle + tests, fmt, clippy -D warnings,
#    6-crate wasm32 check, Rust tests, < 1000 LOC cap)
powershell -NoProfile -ExecutionPolicy Bypass -File scripts\fast_check.ps1

# 2. Full Lean 4.37.0 kernel audit (0 warnings, 0 sorry, standard axioms only) + native verifier
powershell -NoProfile -ExecutionPolicy Bypass -File scripts\verify_lean.ps1 -Theory
powershell -NoProfile -ExecutionPolicy Bypass -File scripts\audit_all_lean.ps1

# 3. Build and run the CLI
cargo build --release -p limb-cli
.\target\release\limb.exe eval --lam "pow (succ (succ zero)) (succ (succ (succ zero)))" --prelude --json
.\target\release\limb.exe prove --lam "(\x. x x) (\x. x x)" --json
.\target\release\limb.exe ait omega --max-bits 32
.\target\release\limb.exe golf --lid 11022 --metric lid --synth-stop 7000
'{"id":1,"method":"version"}' | .\target\release\limb.exe rpc

# 4. Optional: build the PyO3 extension (`limb._native`)
python scripts\build_py.py
$env:PYTHONPATH = "$PWD\python"; python -m unittest discover -s tests -v
```

## For AI Agents

Start with [`AGENTS.md`](AGENTS.md) (invariants, verification runbook, and guardrails), [`docs/DEAD_ENDS.md`](docs/DEAD_ENDS.md) (verified structural walls so you do not repeat closed lines of attack), and [`docs/HOLDOUT_44.md`](docs/HOLDOUT_44.md) (complete technical dossier on `LID 273275001`). For programmatic tool use, launch `limb rpc` (persistent NDJSON server, protocol `limb-rpc-1`, `< 0.1 ms` per warm call, zero floats, base-10 `BigUint` strings) documented in [`docs/BRIDGE_CONTRACT.md`](docs/BRIDGE_CONTRACT.md).

## Documentation

| File | Scope |
|---|---|
| [`AGENTS.md`](AGENTS.md) | Sacred invariants, frozen wire contracts, verification runbook, and agent rules |
| [`CHANGELOG.md`](CHANGELOG.md) | Concise version history through `v1.2.1-rc1` |
| [`docs/BLC43.md`](docs/BLC43.md) | Exhaustive `BLC 4..=43` closure (`0` open), exact `BB_λ(43)`, and `BT`/`BE`/`BW`/`BLI`/`BCTL`/`BRy` certs |
| [`docs/HOLDOUT_44.md`](docs/HOLDOUT_44.md) | Technical dossier on sole `BLC 44` open term `273275001`, Notes 68/72/73 closures, obstructions, and spun-out Lean engines |
| [`docs/FORMAT.md`](docs/FORMAT.md) | Exact `nuevo-lambda` (`GAMMA = 8`) bijection, Elias-gamma, and BLC spec |
| [`docs/SEMANTICS.md`](docs/SEMANTICS.md) | Strong normal-order pure-$\beta$ reduction without $\eta$ and step accounting |
| [`docs/ARCHITECTURE.md`](docs/ARCHITECTURE.md) | Acyclic 6-crate graph, excluded bridges (`limb-py`, `limb-blind`), Lean 4.37.0 theory families, and TCB boundary |
| [`docs/BRIDGE_CONTRACT.md`](docs/BRIDGE_CONTRACT.md) | `limb-rpc-1` NDJSON schema, `limb-py`, `limb-blind`, `limb-counter-ir-1`, and Lean CLI |
| [`docs/BENCHMARKS.md`](docs/BENCHMARKS.md) | Measured benchmarks, `limb-blind` speedups, and verification gate metrics |
| [`docs/DEAD_ENDS.md`](docs/DEAD_ENDS.md) | Verified dead ends (`Ω_λ < 129/1024`, optional `blind-*`, sensible models, RFC Match-Bounds, weak `R_FHB`, root-only GAL cycles) |

## Acknowledgments

Special thanks to [rain-1](https://github.com/rain-1) ([`lambweh`](https://github.com/rain-1/lambweh)) for his immediate response and for inspiring me to bring this milestone across the finish line, and to [John Tromp](https://github.com/tromp) for his support sharing this discovery.

## License

Dual-licensed under [MIT](LICENSE-MIT) or [Apache-2.0](LICENSE-APACHE) at your option. Copyright (c) 2026 David Beteta.
