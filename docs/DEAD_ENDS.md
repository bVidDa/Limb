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

---

## 3. Closing `273275001` (Sole `BLC 44` Open Survivor) via Finite `SELF-COVER` or a Fixed-Arity 1-Parameter `W^[k]` Wrapper

### Attempt
Prove non-normalization of the sole remaining `BLC 44` open term `LID 273275001` (`(\a. a a) (\a b. a (\c. b (\d. c (a d (b c)))))` — non-erasing `lambda-I` `H (H J)`) either by finding a finite `SELF-COVER` cycle in a memoized Böhm-tree / Krivine evaluator or by proving a fixed-arity (`arity = 11`) 1-parameter telescopic wrapper invariant `W^[k]` across rigid-variable scales `fv = 1, 2, 3, ...` in Lean 4 (`ParamHoleReturn`).

### Why it looked promising
- `273275001` is non-erasing (`lambda-I`), so any infinite reduction or subterm self-embedding immediately refutes `HasNormalForm` (`Limb.Theory.LambdaI.lambdaI_no_chain`).
- Between Scale 1 (`fv = 1`, `L0#70`, `M = 134`) and Scale 2 (`fv = 2`, `L0#172`, `M = 23,241,225,338`), the rigid-variable spine grew cleanly from `x182(8) -> fv0(11)` to `x182(8) -> fv0(11) -> fv1(11)` with identical `out = 2,256` and `FRESH: 538 -> 537`, suggesting either a finite fuel countdown (`FRESH` hitting `0`) or a fixed-arity `arity = 11` 1-parameter wrapper `W^[k]` repeating every `~1.734 × 10^8` megas.
- Across all of `L0..L19` (`516,560,652` megas = `1.30 × 10^15` depths), an entire `L19` block reads only `141..205` `EnvNode`s (`< 0.5%` of `ch[4]`) while all four bedrock hashes `ch[0..3]` (`21,054` nodes) remain bit-for-bit frozen.

### Why it failed — exact wall
Pushing the exact zero-MRU trajectory `900,000×` past Scale 2 across Scale 3 (`fv = 3`) to **`M = 1,667,551,249,908,057,523,618,508` megas (`1.668 × 10^24` megas, ~`L51`)** and **`d = 4,025,739,872,330,741,046,712,050,027,921` verified shortcut Böhm-tree depths (`4.026 × 10^30`, `~1.89 × 10^32` greedy depths)** falsified **both** finite `SELF-COVER` and fixed-arity 1-parameter `W^[k]`:
- **Zero leaves and zero finite `SELF-COVER`:** `HIT_LEAF = 0`, `self_covers = 0`, `head = x182`, `old_fv = 2,300`, and bedrock hashes `ch[0..3]` stayed bit-for-bit identical from `M = 140` to `M = 1.60 × 10^24`.
- **`FRESH` stabilizes (NOT a depleting fuel countdown):** At Scale 3 `L0#416` (`M = 308,336,671,225,935,873,206`), `dd = 6549`, `out = 2,256`, **`FRESH = 537`**, with **`2,256 / 2,256` (zero diffs) OutNodes structurally identical to Scale 2 `L0#172`**. Neighbor `L0#414` (`FRESH = 536`) differs only at `out[13]` due to `pick[15]` (`beta = 16`) vs `pick[14]` (`beta = 15`), and the entire Scale-3 base-3 carry ladder (`L0#426..#510`, `M = 2.57 × 10^21 .. 1.65 × 10^24`) preserves exact `out` (`1232..2271`) and `FRESH` (`294..542`) with zero loss.
- **Growing rigid-variable arity (`11 -> 11 -> 19`) falsifies fixed-arity 1-parameter `W^[k]`:** Contrary to the constant-arity prediction (`pat = 267`, `reads = 112`, `fv[2]` arity `11`), Scale 3 `fv[2] = x60960319` jumps to **arity `19` (`11 + 8`)**, yielding `pat = 281 (+77)`, `reads = 116 (+25)` at `L0#414/#416`, and scale ratio `M_S3 / M_S2 = 1.327 × 10^10` (**`76.5×` larger** than `M_S2 / M_S1 = 1.734 × 10^8`).

### Reproducible evidence
- Zero-MRU exact-order trajectory (`L0#70 -> L0#172 -> L0#414/#416`, `M = 1.668 × 10^24`, `d = 4.026 × 10^30`): `100%` alpha-exact raw Krivine replay verification (`mac == raw == learned: true`) on every logged `fv = 3` rule.
- Independent MRU-24 shortcut run reaching `L0#400..#410` (`fv = 3`, `fv2` arity `19`, `M = 1.009 × 10^20 .. 5.909 × 10^20`, `d = 1.250 × 10^27`): `11/11` `fv = 3` rules raw-Krivine verified and `304/304` MRU multi-match divergences verified alpha-exact against sub-rule trees.
- Live-skeleton census across `L0..L19`: `~530` distinct used rules across Scale 1 (`~120–160` with inductive trit-carry factoring); Lean 4.37.0 `ParamHoleReturn` PoC (`PlusSub.trans` + `O(1)` `base3_carry_block` for `3^17` transitions) kernel-checked cleanly with zero `sorry` and standard axioms only, confirming the obstruction is specifically the **2-parameter growing-arity invariant**, not Lean proof size.

### Condition to reopen
Formulate and verify in Lean 4 a **2-parameter (fast-growing-hierarchy) `ParamHoleReturn` invariant** parameterized jointly by `(scale k, rigid-variable arity / counter-width m)` that accounts for the `11 -> 11 -> 19` arity jump and growing scale ratio (validating the framework first on simpler constant-arity `lambda-I` telescopic siblings in `[0, 1B)` such as `LID 547191081` / `BLC45#26`).
