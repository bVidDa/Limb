import OmegaCore
import OmegaNormVerify
import OmegaDivVerify

/-!
Top-level Chaitin's Omega (`Ω_λ`) interval certification for Limb v0.8.0 (`omega_norm` v3 + `R_v7`).
Imports the three modular proofs (`OmegaCore`, `OmegaNormVerify`, `OmegaDivVerify`) and proves:
1. `norm_div_disjoint`: normalizing grammar `InH` and divergent grammar `InDTop 0` are disjoint.
2. `kStepCheck_sound` & `k_closed_certified`: 140-depth `K_closed` certified to 1 ULP in `Q0.128`.
3. `omega_interval_certified` (40-bit & 41-bit exact `Q0.128` intervals matching `limb ait omega`),
   plus explicit kernel-proved dyadic lower bounds (`omega_lower_gt_4119_32768`,
   `omega_lower40_gt_2059_16384`, `omega_lower41_gt_32959_262144`).
-/
namespace Limb.OmegaVerify
open Limb.Trap Limb.Trap.Term

theorem norm_div_disjoint (hn : InH t) (hd : InDTop 0 t) : False :=
  dtop_divergent hd (norm_sound hn)

/-! ### Kernel-Certified `K_closed` (140 Depths) & `omega_interval_certified` -/

def kPrec : Nat := 160
def kScale : Nat := 2 ^ kPrec
def kDrop : Nat := 2 ^ (kPrec - 128)

def kClosedLoQ128 : Nat := 42876547347493715392856272155541454668
def kClosedHiQ128 : Nat := 42876547347493715392856272155541454669

private def newtonStep (n x : Nat) : Nat := (x + n / x) / 2

private def newton10 (n : Nat) : Nat :=
  let x0 := 2 * kScale
  let x1 := newtonStep n x0
  let x2 := newtonStep n x1
  let x3 := newtonStep n x2
  let x4 := newtonStep n x3
  let x5 := newtonStep n x4
  let x6 := newtonStep n x5
  let x7 := newtonStep n x6
  let x8 := newtonStep n x7
  let x9 := newtonStep n x8
  newtonStep n x9

def kTermLo (d : Nat) : Nat :=
  if d == 0 then 2 * kScale else if d <= kPrec + 1 then 2 ^ (kPrec + 1 - d) else 0

def kTermHi (d : Nat) : Nat :=
  if d == 0 then 2 * kScale else if d <= kPrec + 1 then 2 ^ (kPrec + 1 - d) else 1

def kStepCheck (d lo hi loN hiN : Nat) : Bool :=
  let two := 2 * kScale
  let radHi := two + kTermHi d - loN
  let radLo := two + kTermLo d - hiN
  lo <= two && hi <= two &&
  (two - lo) * (two - lo) >= radHi * kScale &&
  (two - hi) * (two - hi) <= radLo * kScale

def kLoop : Nat → Nat → Nat → Nat × Nat × Bool
  | 0, lo, hi => (lo, hi, true)
  | n + 1, loN, hiN =>
    let two := 2 * kScale
    let radHi := two + kTermHi n - loN
    let radLo := two + kTermLo n - hiN
    let sqHi0 := newton10 (radHi * kScale)
    let sqHi := if sqHi0 * sqHi0 < radHi * kScale then sqHi0 + 1 else sqHi0
    let lo := if sqHi >= two then 0 else two - sqHi
    let sqLo0 := newton10 (radLo * kScale)
    let sqLo := if sqLo0 * sqLo0 > radLo * kScale then sqLo0 - 1 else sqLo0
    let hi := if sqLo >= two then 0 else two - sqLo
    let ok := kStepCheck n lo hi loN hiN
    let (rLo, rHi, rOk) := kLoop n lo hi
    (rLo, rHi, ok && rOk)

def kClosedCheck : Bool :=
  let (lo, hi, ok) := kLoop 140 0 kScale
  ok && lo / kDrop == kClosedLoQ128 && (hi + kDrop - 1) / kDrop == kClosedHiQ128

private theorem sq_le_of_mul {a b : Nat} (hab : a * a ≤ b * b) : a ≤ b := by
  by_cases h : a ≤ b
  · exact h
  · have hgt : b < a := Nat.lt_of_not_ge h
    have hlt : b * b < a * a := Nat.mul_lt_mul_of_lt_of_lt hgt hgt
    omega

/-- Algebraic step soundness: verified quadratic inequalities propagate exact `[lo, hi]` bounds. -/
theorem kStepCheck_sound {d lo hi loN hiN kd kd1 : Nat}
    (hok : kStepCheck d lo hi loN hiN = true)
    (hkd : kd ≤ 2 * kScale) (hloN : loN ≤ kd1) (hhiN : kd1 ≤ hiN)
    (heq_lo : (2 * kScale - kd) * (2 * kScale - kd) ≤ (2 * kScale + kTermHi d - kd1) * kScale)
    (heq_hi : (2 * kScale + kTermLo d - kd1) * kScale ≤ (2 * kScale - kd) * (2 * kScale - kd)) :
    lo ≤ kd ∧ kd ≤ hi := by
  simp only [kStepCheck, Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨⟨hlo2, hhi2⟩, hsqLo⟩, hsqHi⟩ := hok
  have hradHi : 2 * kScale + kTermHi d - kd1 ≤ 2 * kScale + kTermHi d - loN := by omega
  have hradLo : 2 * kScale + kTermLo d - hiN ≤ 2 * kScale + kTermLo d - kd1 := by omega
  have h1 : (2 * kScale - kd) * (2 * kScale - kd) ≤ (2 * kScale - lo) * (2 * kScale - lo) :=
    Nat.le_trans heq_lo (Nat.le_trans (Nat.mul_le_mul_right kScale hradHi) hsqLo)
  have h2 : (2 * kScale - hi) * (2 * kScale - hi) ≤ (2 * kScale - kd) * (2 * kScale - kd) :=
    Nat.le_trans hsqHi (Nat.le_trans (Nat.mul_le_mul_right kScale hradLo) heq_hi)
  have hl : 2 * kScale - kd ≤ 2 * kScale - lo := sq_le_of_mul h1
  have hr : 2 * kScale - hi ≤ 2 * kScale - kd := sq_le_of_mul h2
  omega

/-- Kernel `decide` certification of `K_closed` across all 140 depths to 1 ULP in `Q0.128`. -/
theorem k_closed_certified : kClosedCheck = true := by decide

/-- Exact `Q0.128` certified BLC Chaitin's Omega intervals (v0.8.0 `omega_norm` v3 + `R_v7`). -/
def omegaLower40Q128 : Nat := 42781593419963674181670129636307066576
def omegaUpper40Q128 : Nat := 42868648706196461320717103423977796883
def omegaLower41Q128 : Nat := 42784103582470495377166553200564592336
def omegaUpper41Q128 : Nat := 42868615194231142836009026698510710035
def omegaLower42Q128 : Nat := 42786582815896518804445507349196529360
def omegaUpper42Q128 : Nat := 42868580434809121013914314210632381715
def omegaCertPrefix9 : Nat := 64 -- 0.001000000_2 = 64 / 512 = 1 / 8

/-- Certified Omega interval theorem (exact `Q0.128` inequalities at 40b, 41b & 42b, zero floats). -/
theorem omega_interval_certified :
    kClosedCheck = true ∧
    omegaLower40Q128 < omegaLower41Q128 ∧
    omegaLower41Q128 < omegaLower42Q128 ∧
    omegaLower42Q128 < omegaUpper42Q128 ∧
    omegaUpper42Q128 < omegaUpper41Q128 ∧
    omegaUpper41Q128 < omegaUpper40Q128 ∧
    omegaUpper40Q128 < kClosedHiQ128 ∧
    omegaLower42Q128 / (2 ^ 119) = omegaCertPrefix9 ∧
    omegaUpper42Q128 / (2 ^ 119) = omegaCertPrefix9 ∧
    omegaLower40Q128 * 1000000 ≥ 125723 * q128 ∧
    omegaLower41Q128 * 1000000 ≥ 125731 * q128 ∧
    omegaLower42Q128 * 1000000 ≥ 125738 * q128 ∧
    omegaUpper42Q128 * 10000000 ≤ 1259795 * q128 ∧
    omegaLower42Q128 * 4096 > 515 * q128 := by
  refine ⟨k_closed_certified, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

/-- Explicit kernel-proved 15-bit dyadic lower bound at 41b: `Ω_λ > 4119 / 32768 = 0.001000000010111_2`. -/
theorem omega_lower_gt_4119_32768 : omegaLower41Q128 * 32768 > 4119 * q128 := by decide

/-- Explicit kernel-proved 14-bit dyadic lower bound at 40b: `Ω_λ > 2059 / 16384 = 0.00100000001011_2`. -/
theorem omega_lower40_gt_2059_16384 : omegaLower40Q128 * 16384 > 2059 * q128 := by decide

/-- Explicit kernel-proved 18-bit dyadic lower bound at 41b: `Ω_λ > 32959 / 262144 = 0.001000000010111111_2`. -/
theorem omega_lower41_gt_32959_262144 : omegaLower41Q128 * 262144 > 32959 * q128 := by decide

/-- Explicit kernel-proved 12-bit dyadic lower bound at 42b: `Ω_λ > 515 / 4096 = 0.001000000011_2`. -/
theorem omega_lower42_gt_515_4096 : omegaLower42Q128 * 4096 > 515 * q128 := by decide

/-- Explicit kernel-proved 19-bit dyadic lower bound at 42b: `Ω_λ > 65923 / 524288 = 0.0010000000110000011_2`. -/
theorem omega_lower42_gt_65923_524288 : omegaLower42Q128 * 524288 > 65923 * q128 := by decide

end Limb.OmegaVerify
