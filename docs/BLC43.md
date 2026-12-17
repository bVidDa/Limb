# BLC 43-Bit Full-Beta Frontier & `BB_λ(43)`

This technical note documents the Limb-TILC v1.1.0 pure-beta normalization and size-ranking machinery (`BT`, `BE`, `BW`, `EvenBlock`, and `IterateClasses`) closing the 43-bit Binary Lambda Calculus (BLC) positive frontier and formally separating `BB_λ(43)` in Lean 4.37.0 without Mathlib or η-conversion.

## Acknowledgments

- **rain-1 / Astra 6.3**:
  - Limb PR #1 (`SimpleTypes` / homogeneous tower typing without type annotations) and `rain-1/lambweh` note 32 (`beta_types.py`) for the pure-beta STLC route replacing η-contraction on the two 43-bit iteration terms.
  - `rain-1/lambweh` note 26 (`block_halt.py`) and `score43.md` for the even-block counter-growth / operand-decrease proofs, exact normal-form BLC bit-length formulas, and the `BB_λ(43)` comparison.
  - `rain-1/lambweh` (`iterate_classes.py`) for the positive iterate-class abstract evaluator (`lazy`, `constant`, `early`).
- **mxdys** ([BusyBeaverWiki](https://wiki.bbchallenge.org/wiki/Lambda_Calculus)): discovery of the 43-bit `BB_λ(43)` champion `(λx. x x) (λx. x (λy. y C_2 x))`.

## The 14 Open 43-Bit Frontier Terms

Across all 840,914,719 closed 43-bit BLC terms (`1,819,529,156` across `4..=43` bits), Limb v1.0.2 left 14 frontier terms open (`results/coordination43.csv` in `rain-1/lambweh`): 4 normalizing and 10 divergent. Limb `v1.1.0` closes all 14 (**0 open** across `4..=43` bits in `511.8 s`, with all `6,689,927 / 6,689,927` divergent certificates verified live in Lean 4.37.0 in `24.9 s` via `limb_verify blc --jobs 8`):

| # | 43-bit BLC | Verdict | Lambweh Rule | Limb v1.1.0 Mechanism |
|---:|---|---|---|---|
| 1 | `0100010110101000000111001110000101111011010` | **Normal** | `iteration` (note 32) | `BT H <bits> 1` (`Theory/SimpleTypes.lean`) |
| 2 | `0100011010000110011000000111001110000111010` | **Normal** | `iteration` (note 32) | `BT H <bits> 3` (`Theory/SimpleTypes.lean`) |
| 3 | `0100011010000110000101100000011100111010110` | **Normal (`BB_λ(43)`)** | `block_halt` (`pre`, note 26) | `BE pre <bits> 1` + `EvenBlockKind::Pre(1)` (`>2^^^^4`) |
| 4 | `0100011010000101100000011100111010000110110` | **Normal (runner-up)** | `block_halt` (`post`, note 26) | `BE post <bits> 1` + `EvenBlockKind::Post` (`>2^^^u64::MAX`) |
| 5 | `0001000101101010000001100101101100110001110` | Divergent | `nf_flow` | `BW` / `BC` (`Theory/CounterMarks.lean`, dead-λ peel) |
| 6 | `0001100100011010000110000111001011100011010` | Divergent | `weight` | `BW` / `BA` (`Theory/Rates.lean`, required-subterm peel) |
| 7 | `0100011010000101100000000110010111101011010` | Divergent | non-erasing (note 34) | `BLI` (`Theory/LambdaI.lean` + `Theory/NonErasing.lean`) |
| 8 | `0100011010000101100000000111100110011101010` | Divergent | non-erasing (note 34) | `BCTL` (`Theory/Ctl.lean`, CPS Krivine-Full) |
| 9 | `0100011010000101100001011100011001110100010` | Divergent | `relay` | `BRy L` (`Theory/Relay.lean`, loop-back relay) |
| 10 | `0100011010000101100001110010111000110100010` | Divergent | `relay` | `BRy L` (`Theory/Relay.lean`, loop-back relay) |
| 11 | `0100011010000110000101011100011001110100010` | Divergent | `relay` | `BRy L` (`Theory/Relay.lean`, loop-back relay) |
| 12 | `0100011010000110000101110010111000110100010` | Divergent | `relay` | `BRy L` (`Theory/Relay.lean`, loop-back relay) |
| 13 | `0100011010000110000110000101100000111110110` | Divergent | `nf_flow` | `BCTL` (`Theory/Ctl.lean`, CPS Krivine-Full) |
| 14 | `0100011010000110010110000000011110011101010` | Divergent | non-erasing (note 34) | `BLI` (`Theory/LambdaI.lean` + `Theory/NonErasing.lean`) |

## Certificate Formats & Formal Soundness

### `BT` — Pure-Beta STLC Strong Normalization (`lean/Theory/SimpleTypes.lean`, `crates/limb-prove/src/typed.rs`)

Formalizes Kripke-Tait reducibility candidates (`Red`, `CR1`–`CR3`, `fundamental`, `HasType.of_iterDev`) for pure untyped β-reduction (zero η, zero `partial`, standard axioms only):

- **Homogeneous tower (`BT H <bits> <k>`)**: checks `iterDev k t` in O(n) time against the homogeneous type tower `T(0) = o`, `T(i+1) = T(i) → T(i)` with zero type annotations.
  - Term #1 (`(λx. x x x) L`, `L = λf x. f (f (λz. f x z))`) reaches `L L L` at `k = 1`.
  - Term #2 (`(λx. x x) (λx. x (x M))`, `M = λf x. f (f (λz. x z))`) reaches a pure `M` tree at `k = 3`.
- **General Church-annotated STLC (`BT G <bits> <k> <pool> <binder_ids>`)**: Rust performs Hindley-Milner union-find with occurs check over `0..=4` complete developments (`≤ 512` opcodes) and emits a DAG-shared type pool (`o`, `i>j`) plus preorder binder indices; Lean replays `inferTy` by structural recursion.

### `BE` & `EvenBlock` (`lean/Theory/DecoratedChurch.lean`, `crates/limb-eval/src/grammar/even_blocks.rs`)

Formalizes both pure-beta even-block families (`BE pre <bits> <k>` for even `2k ≥ 2`, `BE post <bits> 1` for `k = 1`) together with exact normal forms, `blcBits`, and `SizeRank` integration (`SymbolCore::EvenBlock`):

- **Winner (`BE pre <bits> 1`)**: `(λx. x x) F` with `F = λx. x (λy. y C_2 x)` (`0100011010000110000101100000011100111010110`).
  - Reduces under pure β to `λz. Upre(2, M)` where `H_0 = 1`, `H_{r+1} = 2^{H_r}`, `B_n(x) = n^{2^x}`, `S(n) = B_n^{5n-1}(n)`, `G(t) = S^{t/2}(2)`, and `M = G(G(H_8))`.
  - Lean theorem `blcBits_lam_Upre2`: exact Tromp BLC size is `(M + 56) · 2^{M - 1} - 24`.
  - Lean theorem `bb43_winner_gt_hex2_4`: `2 ↑↑↑↑ 4 < blcBits(λz. Upre(2, M))`.
  - `SizeRank`: `SizeRank::Hyper { arrows: 4, count: 4, dead_lams: 0 }` (`>2^^^^4`).
- **Runner-up (`BE post <bits> 1`)**: `(λx. x x) J` with `J = λx. x C_2 (λy. y x)` (`0100011010000101100000011100111010000110110`).
  - Reduces under pure β to Church numeral `C_{2^Y}` where `R(x) = H_{4x+4}` and `Y = R^{H_5 / 2}(2)`.
  - Exact Tromp BLC size is `5 · 2^Y + 6`.
  - Lean theorem `bb43_winner_beats_runner_up`: strictly smaller than the `BB_λ(43)` winner (`blcBits(C_{2^Y}) < blcBits(λz. Upre(2, M))`).
  - `SizeRank`: `SizeRank::Hyper { arrows: 3, count: u64::MAX, dead_lams: 0 }`.
- **Decorated Church numerals (`DecNum`)**: Lean theorem `DecNum.blcBits_le` proves every simplified pure-beta decorated numeral `C_n` is normal with `blcBits ≤ 16 · (n + 2)^2`.

### `BW` — Dead-Lambda Peeling & Required-Position Wrapping (`crates/limb-prove/src/peel.rs`)

Extracts closed subterms in required positions (`lam` bodies and children of neutral applications) after `0..=2` leftmost-outermost β-steps, lifting any inner certificate to the original term:

```text
BW <orig_blc> <pre_paths|-> <req_path> | <inner_line>
```

### Pure-Beta Positive Iterate Classes (`crates/limb-prove/src/iterate_classes.rs`, `lean/Theory/DecoratedChurch.lean`)

Abstractly evaluates closed λ-terms over beta-conversion classes (`N`, `R`, `Const(C)`, `Lambda`, `P(A)`) under `lazy`, `constant`, and `early` simplification policies (strictly pure β: `C_0 ∉ N`). All class inference rules (`cls_NN`, `cls_NA`, `cls_NP`, `cls_Const`, `cls_R`, `cls_P_ind`, `cls_lam_sub_P`, `cls_norm_lam`) are formalized in `lean/Theory/DecoratedChurch.lean`.
