# Dead Ends & Verified Walls

This document records technical approaches that were investigated, measured against exact walls, and intentionally abandoned so future work does not repeat them without new leverage.

---

## 1. Pushing Chaitin's `Ω_λ` Certified Upper Bound Below `129/1024` (`9 → 12` Binary Digits) via Static `Trap.Safe` / Affine Grammars (`R_v8`) or `43..45`-Bit Census

### Attempt
Certify `Ω_λ < 129/1024 = 0.1259765625` (advancing certified binary digits from `9` to `12`, `0.001000000011..._2`) by extending the `v0.8.0` `R_v7` divergent tail grammar with static `Trap.Safe` / erasing-affine (`R_v8`) rules, or by pushing the exhaustive BLC census from `42` bits to `43..45` bits.

### Why it looked promising
- At `max_bits = 42` (`0` open), `v0.8.0` certified `Ω_λ ∈ [0.12573846597, 0.12597943533]`, leaving a gap of only `2.872822 × 10^-6` above `129/1024 = 0.1259765625`.
- Exact-distribution Boltzmann sampling (`M = 80,000` samples over `n ∈ [43, 200]`, `477` proven divergent, `0` unknown) confirmed that the true value lies safely below the threshold: `div_tail(>42) = 10.597 ± 0.484 × 10^-6`, corresponding to `Ω_λ ≈ 0.12597427 ± 0.00000048` (`~4.7σ` below `129/1024`).
- In `v0.8.0`, tightening `R_v7` (`136` `Trap.Safe` rows) and extending the census from `40` to `42` bits had already tightened the interval by `12.9 %`, suggesting one more static grammar pass (`R_v8`) or `1..3` extra census bits might cross `129/1024`.

### Why it failed — exact wall
Crossing `129/1024` requires certifying `div_tail(>42) >= 8.304396 × 10^-6` (`78.4 %` of the true divergent tail, i.e., `+2.872822 × 10^-6` over `R_v7`'s `5.431574 × 10^-6`). Static `0`-step / affine grammars and small census extensions hit a hard structural ceiling below `78.4 %`:
- Capturing `100 %` of `rDivRows` (`136` rows, `0` β-steps) saturates at `6.820 × 10^-6` (`64.4 %` of the tail).
- Even an upper-bound oracle combining `rDivRows` + the top-60 curated safe tables + **all** erasing/affine (`<= 1` variable occurrence) β-redexes anywhere in a term tops out at `8.242 × 10^-6` (`77.8 %`), still short of `8.304396 × 10^-6`.
- Concrete Lean-sound `R_v8` extensions (`E1 + E2_sound + E3`) yield only `~0.12–0.17 × 10^-6`.
- Extending the exhaustive BLC census adds only `~0.10 × 10^-6` per bit across `43..45` bits while roughly doubling census runtime and verification volume at every bit.

### Reproducible evidence
- Boltzmann exact-distribution estimate (`M = 80,000`, `n ∈ [43, 200]`, `477` proven divergent, `0` unknown):
  - True `div_tail(>42) = 10.597 ± 0.484 × 10^-6`
  - True `Ω_λ ≈ 0.12597427 ± 0.00000048` (`~4.7σ` below `129/1024 = 0.1259765625`)
- Required threshold vs. achieved ceilings (`div_tail(>42)` in units of `10^-6`):
  - `R_v7` certified (`v0.8.0`): `5.431574` (`51.3 %`)
  - Concrete sound `R_v8` (`E1 + E2_sound + E3`): `+0.12..0.17`
  - Exhaustive census `43b..45b`: `~+0.10` per bit (`~2×` runtime per bit)
  - `100 %` of `rDivRows` (`136` rows, `0` β-steps): `6.820` (`64.4 %`)
  - `rDivRows + top-60 curated tables` + all erasing/affine (`<= 1` occ) β-redexes everywhere: `8.242` (`77.8 %`)
  - **Threshold to cross `129/1024`:** `8.304396` (`78.4 %`, `+2.872822` over `R_v7`)
  - Duplicating complete-development (`dev1`/`dev2`) ceiling: `8.464` (`79.9 %`) — first regime that crosses the wall.

### Condition to reopen
Design and formally certify in Lean 4 (`OmegaDivVerify.lean` / `OmegaVerify.lean`) a multi-step **duplicating complete-development** (`dev1`/`dev2`) divergent grammar that safely tracks `>= 2`-occurrence substitutions in the generating-function lower bound (where the measured tail contribution crosses the `8.304396 × 10^-6` wall at `8.464 × 10^-6`, `79.9 %`).

---

## 2. Putting `blind-*` as an `optional = true` Path Dependency Inside the Root `Limb` Cargo Workspace

### Attempt
Integrate `Blind` acceleration directly into the root `Limb` Cargo workspace by declaring `blind-bigint`, `blind-codec`, `blind-ir`, and `blind-core` as `optional = true` path dependencies (`../../../Blind/crates/...`) behind a non-default Cargo feature (`default = []`).

### Why it looked promising
- Keeping the bridge inside the main workspace would allow a single `cargo build --features blind` invocation from the repository root without a separate `--manifest-path`.
- On the surface, `optional = true` with `default = []` appears to isolate standalone users from `Blind` crates unless the feature is explicitly enabled.

### Why it failed — exact wall
Cargo unconditionally resolves and parses the `Cargo.toml` of **every** declared `[dependencies]` path entry during workspace metadata and lockfile resolution — even when the dependency is marked `optional = true` and disabled by `default = []`.
- On standalone `Limb-TILC` checkouts where the sibling `../Blind` repository is absent, every `cargo` command (`cargo check`, `cargo test`, `cargo clippy`) fails immediately at manifest resolution.
- Even when `../Blind` is present, declaring optional `blind-*` dependencies in the root workspace pollutes root `Cargo.lock` with `Blind`'s transitive dependency tree (`serde`, `syn`, `rustc-hash`, etc.), violating `Limb`'s minimal 5-external-dependency core workspace (`num-bigint`, `num-integer`, `num-traits`, `rayon`, `smallvec`).

### Reproducible evidence
- Adding `blind-core = { path = "../../Blind/crates/blind-core", optional = true }` under `[dependencies]` with `default = []` immediately causes `cargo metadata` / `cargo check` to fail when `../Blind` is missing and injects `blind-*`, `serde`, `syn`, and `rustc-hash` into root `Cargo.lock`.
- Solution adopted in `v0.9.0`: place the bridge in an excluded standalone crate `crates/limb-blind` (with its own `[workspace]` table and lockfile, listed in root `Cargo.toml`'s `exclude = ["crates/limb-py", "crates/limb-blind"]`), mirroring `crates/limb-py`. Root `Cargo.lock` remains untouched and `Limb` builds standalone without `../Blind`.

### Condition to reopen
Only if `blind-*` crates are published to a registry (e.g., crates.io) with zero unwanted transitive dependency impact on the core workspace — or if Cargo adds genuine lazy resolution for disabled optional path dependencies — AND `Limb`'s core dependency/lockfile policy is explicitly relaxed.
