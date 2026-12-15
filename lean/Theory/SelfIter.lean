import Theory.Common
import Theory.Church
import Theory.Iterators

/-!
Pure beta-calculus (zero eta) theory of self-applied Church iterators `F_k = λa. a c_k a`,
exact normal forms `λx. B_F(N)`, exact Tromp BLC bit-lengths `22 * 2^N - 18` for `F_2`,
and kernel-certified theorems for the 40-bit BLC witnesses:
- LID `623394225`: `(\a. a (a a)) F_2 ->* λx. B_F(n_2)` (`n_2 > 2 ↑↑ 33`)
- LID `623394177`: `(\a. a a a) F_2 ->* λx. B_F(n_16)` (`n_16 > 2 ↑↑↑ 17`, true `BB_λ(40)`).
-/
namespace Limb.Theory.SelfIter
open Limb.Trap Limb.Trap.Term Limb.Verify Limb.Theory.Common Limb.Theory.Church Limb.Theory.Iterators

/-- Self-applying Church iterator `F_k = λa. a c_k a`. -/
def Fk (k : Nat) : Term := lam (app (app (var 0) (num k)) (var 0))

/-- Super-exponential step `f_k(n) = n^(k^n)`. -/
def fk (k n : Nat) : Nat := n ^ (k ^ n)

/-- `m`-fold iteration `f_k^m(n)`. -/
def fkIter (k : Nat) : Nat → Nat → Nat
  | 0, n => n
  | m + 1, n => fk k (fkIter k m n)

/-- Self-iteration recurrence `m ↦ m * f_k^m(k)` iterated `j` times from `m`. -/
def selfStep (k : Nat) : Nat → Nat → Nat
  | 0, m => m
  | j + 1, m => let r := selfStep k j m; r * fkIter k r k

/-- Exact unfolded body `B_F(k, N)` of `F_k^N (var 0)`. -/
def BF (k : Nat) : Nat → Term
  | 0 => var 0
  | n + 1 => app (app (BF k n) (num k)) (BF k n)

/-- Exact Tromp Binary Lambda Calculus (BLC) bit-length of a de Bruijn term. -/
def blcBits : Term → Nat
  | var i => i + 2
  | lam b => 2 + blcBits b
  | app f x => 2 + blcBits f + blcBits x

/-- Base-2 tetration `2 ↑↑ n`. -/
def tet2 : Nat → Nat
  | 0 => 1
  | n + 1 => 2 ^ tet2 n

/-- Base-2 pentation `2 ↑↑↑ n`. -/
def pent2 : Nat → Nat
  | 0 => 1
  | n + 1 => tet2 (pent2 n)

theorem lift_Fk (k d : Nat) : lift d (Fk k) = Fk k := by
  simp [Fk, lift, lift_num]

theorem subst_Fk (k d : Nat) (t : Term) : subst d t (Fk k) = Fk k := by
  simp [Fk, subst, subst_num]

theorem fk_pos {k n : Nat} (hn : 0 < n) : 0 < fk k n :=
  Nat.pow_pos hn

theorem fkIter_pos {k n : Nat} (m : Nat) (hn : 0 < n) : 0 < fkIter k m n := by
  induction m with
  | zero => exact hn
  | succ _ ih => exact fk_pos ih

/-- Pure beta: `F_k c_n ->* c_{n^(k^n)}` for all `k ≥ 1, n ≥ 1` (zero eta). -/
theorem apply_Fk (k n : Nat) (hk : 0 < k) (hn : 0 < n) :
    Steps (app (Fk k) (num n)) (num (fk k n)) := by
  apply Steps.next Beta.root
  simp only [subst, subst_num]
  exact pair (exp k n hn) .refl (Nat.pow_pos hk)

/-- Pure beta: `F_k^m c_n ->* c_{f_k^m(n)}` for all `k ≥ 1, n ≥ 1`. -/
theorem iter_Fk_num (k m n : Nat) (hk : 0 < k) (hn : 0 < n) :
    Steps (iter m (Fk k) (num n)) (num (fkIter k m n)) := by
  induction m with
  | zero => exact .refl
  | succ m ih =>
    exact (ih.context (app (Fk k)) Beta.right).trans (apply_Fk k _ hk (fkIter_pos m hn))

/-- Pure beta: `F_k F_k ->* repeated (f_k(k)) F_k` for `k ≥ 1`. -/
theorem Fk_self (k : Nat) (hk : 0 < k) :
    Steps (app (Fk k) (Fk k)) (repeated (fk k k) (Fk k)) := by
  apply Steps.next Beta.root
  simp only [subst, subst_num]
  have h1 := (apply_Fk k k hk hk).context (fun t => app t (Fk k)) Beta.left
  exact h1.trans (apply_num (fk k k) (Fk k))

/-- Pure beta: `F_k (repeated m F_k) ->* repeated (m * f_k^m(k)) F_k` for `k ≥ 1`. -/
theorem Fk_repeated (k m : Nat) (hk : 0 < k) :
    Steps (app (Fk k) (repeated m (Fk k))) (repeated (m * fkIter k m k) (Fk k)) := by
  apply Steps.next Beta.root
  simp only [subst, subst_num]
  have hApp : Steps (app (repeated m (Fk k)) (num k)) (num (fkIter k m k)) := by
    apply Steps.next Beta.root
    rw [subst_iter, sub_lift]
    exact iter_Fk_num k m k hk hk
  exact (hApp.context (fun t => app t (repeated m (Fk k))) Beta.left).trans
    (repeat_repeat m (fkIter k m k) (Fk k))

/-- Pure beta: `F_k^j (repeated m F_k) ->* repeated (selfStep k j m) F_k`. -/
theorem iter_Fk_repeated (k : Nat) (hk : 0 < k) (j m : Nat) :
    Steps (iter j (Fk k) (repeated m (Fk k))) (repeated (selfStep k j m) (Fk k)) := by
  induction j with
  | zero => exact .refl
  | succ j ih =>
    exact (ih.context (app (Fk k)) Beta.right).trans (Fk_repeated k _ hk)

theorem iter_Fk_BF (k N : Nat) : Steps (iter N (Fk k) (var 0)) (BF k N) := by
  induction N with
  | zero => exact .refl
  | succ N ih =>
    refine (ih.context (app (Fk k)) Beta.right).trans ?_
    apply Steps.next Beta.root
    simp only [BF, subst, subst_num]
    exact .refl

theorem repeated_to_BF (k N : Nat) : Steps (repeated N (Fk k)) (lam (BF k N)) := by
  unfold repeated
  rw [lift_Fk]
  exact (iter_Fk_BF k N).context lam Beta.body

theorem neutral_BF (k N : Nat) : Normal (BF k N) ∧ ∀ t, BF k N ≠ lam t := by
  induction N with
  | zero =>
    refine ⟨?_, fun _ eq => nomatch eq⟩
    rintro ⟨_, s⟩
    cases s
  | succ N ih =>
    have hLeft := neutral_app ih.1 ih.2 (normal k)
    exact ⟨neutral_app hLeft (fun _ eq => nomatch eq) ih.1, fun _ eq => nomatch eq⟩

theorem normal_lam_BF (k N : Nat) : Normal (lam (BF k N)) := by
  rintro ⟨_, s⟩
  cases s with
  | body q => exact (neutral_BF k N).1 ⟨_, q⟩

theorem blcBits_num (n : Nat) : blcBits (num n) = 5 * n + 6 := by
  suffices blcBits (iter n (var 1) (var 0)) = 5 * n + 2 by
    simp only [num, blcBits, this]
    omega
  induction n with
  | zero => decide
  | succ n ih =>
    simp only [iter, blcBits, ih]
    omega

theorem blcBits_BF2_add (N : Nat) : blcBits (BF 2 N) + 20 = 22 * 2 ^ N := by
  induction N with
  | zero => decide
  | succ N ih =>
    have h2 : blcBits (num 2) = 16 := blcBits_num 2
    simp only [BF, blcBits, h2, Nat.pow_succ, ← Nat.mul_assoc 22 (2 ^ N) 2]
    omega

/-- Exact BLC bit-length `22 * 2^N - 18` for the normal form `λx. B_F(2, N)`. -/
theorem blcBits_lam_BF2 (N : Nat) : blcBits (lam (BF 2 N)) = 22 * 2 ^ N - 18 := by
  have h := blcBits_BF2_add N
  simp only [blcBits]
  omega

theorem pow2_gt (n : Nat) : n < 2 ^ n := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [Nat.pow_succ]
    omega

theorem tet2_strict_mono {a b : Nat} (h : a < b) : tet2 a < tet2 b := by
  induction h with
  | refl => exact pow2_gt _
  | step _ ih => exact Nat.lt_trans ih (pow2_gt _)

theorem tet2_mono {a b : Nat} (h : a ≤ b) : tet2 a ≤ tet2 b := by
  rcases Nat.eq_or_lt_of_le h with rfl | hlt
  · exact Nat.le_refl _
  · exact Nat.le_of_lt (tet2_strict_mono hlt)

theorem fkIter2_ge_tet2 (m : Nat) (hm : 1 ≤ m) : tet2 (2 * m + 1) ≤ fkIter 2 m 2 := by
  induction m with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero => decide
    | succ k =>
      have hPrev := ih (Nat.succ_pos k)
      have hTwo : 2 ≤ fkIter 2 (k + 1) 2 :=
        Nat.le_trans (show 2 ≤ tet2 (2 * (k + 1) + 1) from
          tet2_mono (a := 1) (by omega)) hPrev
      have hStep : 2 ^ (2 ^ fkIter 2 (k + 1) 2) ≤ fk 2 (fkIter 2 (k + 1) 2) :=
        Nat.pow_le_pow_left hTwo _
      have hPow1 : 2 ^ tet2 (2 * (k + 1) + 1) ≤ 2 ^ fkIter 2 (k + 1) 2 :=
        Nat.pow_le_pow_right (by decide) hPrev
      have hPow2 : 2 ^ (2 ^ tet2 (2 * (k + 1) + 1)) ≤ 2 ^ (2 ^ fkIter 2 (k + 1) 2) :=
        Nat.pow_le_pow_right (by decide) hPow1
      have hEq : tet2 (2 * (k + 2) + 1) = 2 ^ (2 ^ tet2 (2 * (k + 1) + 1)) := by
        show tet2 (2 * (k + 1) + 1 + 2) = _
        rfl
      rw [hEq]
      exact Nat.le_trans hPow2 hStep

/-- Exact iteration counts for 40b #2 (`F (F F)`) and 40b #1 (`F F F`). -/
def n2 : Nat := selfStep 2 1 16
def n16 : Nat := selfStep 2 15 16

theorem tet2_pos (n : Nat) : 0 < tet2 n := by
  cases n with
  | zero => decide
  | succ _ => exact Nat.pow_pos (by decide)

theorem n2_gt_tet2_33 : tet2 33 < n2 := by
  have h1 : tet2 33 ≤ fkIter 2 16 2 := fkIter2_ge_tet2 16 (by decide)
  have hPos : 0 < tet2 33 := tet2_pos 33
  have hEq : n2 = 16 * fkIter 2 16 2 := by
    rw [n2, selfStep, selfStep]
  rw [hEq]
  calc tet2 33 < 16 * tet2 33 := by omega
    _ ≤ 16 * fkIter 2 16 2 := Nat.mul_le_mul_left 16 h1

theorem selfStep2_gt_pent2 (j : Nat) : pent2 (j + 2) < selfStep 2 j 16 := by
  induction j with
  | zero => decide
  | succ j ih =>
    have hm1 : 1 ≤ selfStep 2 j 16 := Nat.le_trans (Nat.succ_pos _) ih
    have hlt : pent2 (j + 2) < 2 * selfStep 2 j 16 + 1 := by omega
    have h1 : pent2 (j + 3) < tet2 (2 * selfStep 2 j 16 + 1) := tet2_strict_mono hlt
    have h2 : tet2 (2 * selfStep 2 j 16 + 1) ≤ fkIter 2 (selfStep 2 j 16) 2 :=
      fkIter2_ge_tet2 (selfStep 2 j 16) hm1
    have h3 : fkIter 2 (selfStep 2 j 16) 2 ≤ selfStep 2 j 16 * fkIter 2 (selfStep 2 j 16) 2 :=
      Nat.le_mul_of_pos_left _ hm1
    rw [selfStep]
    exact Nat.lt_of_lt_of_le h1 (Nat.le_trans h2 h3)

/-- Pentation lower bound for 40b #1 (`F F F`): `n_16 > 2 ↑↑↑ 17`. -/
theorem n16_gt_pent2_17 : pent2 17 < n16 :=
  selfStep2_gt_pent2 15

/-- Certified pure-beta theorem for 40b #2 `(\a. a (a a)) F_2` (LID `623394225`). -/
theorem lid623394225_certified :
    ∃ t, decode 623394225 = some t ∧
      Steps t (lam (BF 2 n2)) ∧
      Normal (lam (BF 2 n2)) ∧
      blcBits (lam (BF 2 n2)) = 22 * 2 ^ n2 - 18 ∧
      tet2 33 < n2 := by
  let term := app (lam (app (var 0) (app (var 0) (var 0)))) (Fk 2)
  refine ⟨term, rfl, ?_, normal_lam_BF 2 n2, blcBits_lam_BF2 n2, n2_gt_tet2_33⟩
  apply Steps.next Beta.root
  simp only [subst]
  have hFF : Steps (app (Fk 2) (Fk 2)) (repeated 16 (Fk 2)) := Fk_self 2 (by decide)
  have hEq : n2 = 16 * fkIter 2 16 2 := by rw [n2, selfStep, selfStep]
  have hStep : Steps (app (Fk 2) (app (Fk 2) (Fk 2))) (repeated n2 (Fk 2)) := by
    rw [hEq]
    exact (hFF.context (app (Fk 2)) Beta.right).trans (Fk_repeated 2 16 (by decide))
  exact hStep.trans (repeated_to_BF 2 n2)

/-- Certified pure-beta theorem for 40b #1 `(\a. a a a) F_2` (LID `623394177`, true `BB_λ(40)`). -/
theorem lid623394177_certified :
    ∃ t, decode 623394177 = some t ∧
      Steps t (lam (BF 2 n16)) ∧
      Normal (lam (BF 2 n16)) ∧
      blcBits (lam (BF 2 n16)) = 22 * 2 ^ n16 - 18 ∧
      pent2 17 < n16 := by
  let term := app (lam (app (app (var 0) (var 0)) (var 0))) (Fk 2)
  refine ⟨term, rfl, ?_, normal_lam_BF 2 n16, blcBits_lam_BF2 n16, n16_gt_pent2_17⟩
  apply Steps.next Beta.root
  simp only [subst]
  have hFF : Steps (app (Fk 2) (Fk 2)) (repeated 16 (Fk 2)) := Fk_self 2 (by decide)
  have hApply : Steps (app (repeated 16 (Fk 2)) (Fk 2)) (iter 16 (Fk 2) (Fk 2)) := by
    apply Steps.next Beta.root
    rw [subst_iter, sub_lift]
    exact .refl
  have hInner : Steps (iter 16 (Fk 2) (Fk 2)) (repeated n16 (Fk 2)) := by
    have h1 : Steps (iter 15 (Fk 2) (app (Fk 2) (Fk 2)))
        (iter 15 (Fk 2) (repeated 16 (Fk 2))) := by
      have ctx : ∀ k x y, Steps x y → Steps (iter k (Fk 2) x) (iter k (Fk 2) y) := by
        intro k x y hxy
        induction k with
        | zero => exact hxy
        | succ _ ih => exact ih.context (app (Fk 2)) Beta.right
      exact ctx 15 _ _ hFF
    have hEq : iter 16 (Fk 2) (Fk 2) = iter 15 (Fk 2) (app (Fk 2) (Fk 2)) := by
      rw [show (16 : Nat) = 1 + 15 by decide, iter_add]
      rfl
    rw [hEq]
    exact h1.trans (iter_Fk_repeated 2 (by decide) 15 16)
  exact ((hFF.context (fun u => app u (Fk 2)) Beta.left).trans
    (hApply.trans hInner)).trans (repeated_to_BF 2 n16)

end Limb.Theory.SelfIter
