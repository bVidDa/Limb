import Trap
import Confluence
import Links
import Theory.Church
/-!
Pure-beta (zero eta) theory of:
1. Decorated Church numerals (`DecNum`), normality, and `blcBits ≤ 16 * (n + 2)^2`.
2. Even-block iterators (`EvenBlock`: `pre` for even `2k ≥ 2`, `post` for `k = 1`),
   exact normal forms & BLC bit-lengths, certifying that the `BB_λ(43)` winner
   `0100011010000110000101100000011100111010110` has `blcBits = (M + 56) * 2^(M - 1) - 24 > 2^^^^4`
   and strictly beats the runner-up `0100011010000101100000011100111010000110110`.
3. Pure-beta `Joined`-based `IterateClasses` soundness lemmas (`N`, `R`, `Const C`, `P(A)`).
4. Decidable `BE` line verifier `verifyBlcEvenBlockLine` and soundness theorem.
Credits: Even-block and iterate-class constructions due to rain-1 / lambweh.
Zero `sorry`, zero `partial`, zero warnings, standard Lean axioms only.
-/
namespace Limb.Theory.DecoratedChurch
open Limb.Trap Limb.Trap.Term Limb.Verify Limb.Theory.Common Limb.Theory.Church

-- ============================================================================
-- 1. Pure-Beta Spine, Lift/Subst, BLC Size, and Generic Pusher Helpers
-- ============================================================================

def blcBits : Term → Nat
  | var i => i + 2
  | lam b => 2 + blcBits b
  | app f x => 2 + blcBits f + blcBits x
def freeCount (d : Nat) : Term → Nat
  | var i => if i < d then 0 else 1
  | lam b => freeCount (d + 1) b
  | app f a => freeCount d f + freeCount d a
def varCount : Term → Nat
  | var _ => 1
  | lam b => varCount b
  | app f a => varCount f + varCount a
theorem freeCount_le_varCount (d : Nat) (t : Term) : freeCount d t ≤ varCount t := by
  induction t generalizing d with
  | var _ => simp only [freeCount, varCount]; split <;> omega
  | lam _ ih => exact ih (d + 1)
  | app _ _ ihf iha => simp only [freeCount, varCount]; have := ihf d; have := iha d; omega
theorem blcBits_lift (d : Nat) (t : Term) : blcBits (lift d t) = blcBits t + freeCount d t := by
  induction t generalizing d with
  | var _ => simp only [lift, blcBits, freeCount]; split <;> omega
  | lam _ ih => simp only [lift, blcBits, freeCount, ih (d + 1)]; omega
  | app _ _ ihf iha => simp only [lift, blcBits, freeCount, ihf d, iha d]; omega
theorem freeCount_lift_succ (d : Nat) (t : Term) : freeCount (d + 1) (lift d t) = freeCount d t := by
  induction t generalizing d with
  | var _ => simp only [lift, freeCount]; split <;> split <;> first | rfl | omega
  | lam _ ih => exact ih (d + 1)
  | app _ _ ihf iha => simp only [lift, freeCount, ihf d, iha d]
theorem varCount_lift (d : Nat) (t : Term) : varCount (lift d t) = varCount t := by
  induction t generalizing d with
  | var _ => rfl
  | lam _ ih => exact ih (d + 1)
  | app _ _ ihf iha => simp only [lift, varCount, ihf d, iha d]
theorem lift_num (d n : Nat) : lift d (num n) = num n := by
  rw [num, lift, lift, lift_iter]; simp [lift]
theorem subst_num (d n : Nat) (t : Term) : subst d t (num n) = num n := by
  rw [num, subst, subst, subst_iter]; simp [subst]
theorem freeCount_num (d n : Nat) : freeCount d (num n) = 0 := by
  suffices ∀ m k, freeCount (k + 2) (iter m (var 1) (var 0)) = 0 from this n d
  intro m k; induction m with
  | zero => simp [iter, freeCount]
  | succ _ ih => simp [iter, freeCount, ih]
theorem blcBits_num (n : Nat) : blcBits (num n) = 5 * n + 6 := by
  suffices blcBits (iter n (var 1) (var 0)) = 5 * n + 2 by simp only [num, blcBits, this]; omega
  induction n with | zero => decide | succ _ ih => simp only [iter, blcBits, ih]; omega
theorem subst_zero_lift_one (t : Term) : subst 0 (var 0) (lift 1 t) = t := by
  suffices ∀ k t, subst k (var k) (lift (k + 1) t) = t from this 0 t
  intro k t; induction t generalizing k with
  | var i =>
    simp only [lift, subst]
    by_cases h : i < k + 1
    · by_cases h2 : i < k
      · simp [h, h2]
      · have heq : i = k := by omega
        subst heq; simp
    · simp [h, show ¬ (i + 1 < k) by omega, show i + 1 ≠ k by omega]
  | lam _ ih =>
    simp only [lift, subst, Nat.not_lt_zero, ↓reduceIte]
    exact congrArg lam (ih (k + 1))
  | app _ _ ihf iha => simp only [lift, subst, ihf k, iha k]
theorem apply_both (n : Nat) (f x : Term) : Steps (app (app (num n) f) x) (iter n f x) := by
  refine ((apply_num n f).context (fun g => app g x) Beta.left).trans ?_
  apply Steps.next Beta.root; rw [subst_iter, sub_lift]; exact .refl
theorem steps_app {f f' a a' : Term} (hf : Steps f f') (ha : Steps a a') :
    Steps (app f a) (app f' a') :=
  (hf.context (fun g => app g a) Beta.left).trans (ha.context (app f') Beta.right)
theorem beta_lift_of {d : Nat} {t u : Term} (h : Beta t u) : Beta (lift d t) (lift d u) := by
  induction h generalizing d with
  | root => simp only [lift]; rw [lift_sub_hi _ _ (Nat.zero_le d)]; exact .root
  | body _ ih => exact .body (ih (d := d + 1))
  | left _ ih => exact .left ih
  | right _ ih => exact .right ih
theorem steps_lift_of {d : Nat} {t u : Term} (h : Steps t u) : Steps (lift d t) (lift d u) := by
  induction h with
  | refl => exact .refl
  | next s _ ih => exact .next (beta_lift_of s) ih
theorem neutral_app {f a : Term} (hf : Normal f) (hnl : ∀ b, f ≠ lam b) (ha : Normal a) :
    Normal (app f a) := by
  rintro ⟨_, s⟩; cases s with
  | root => exact hnl _ rfl
  | left s' => exact hf ⟨_, s'⟩
  | right s' => exact ha ⟨_, s'⟩
theorem normal_var (i : Nat) : Normal (var i) := by rintro ⟨_, s⟩; cases s
theorem normal_lift_iff (d : Nat) (t : Term) :
    (Normal t → Normal (lift d t)) ∧ ((∀ b, t ≠ lam b) → ∀ b, lift d t ≠ lam b) := by
  induction t generalizing d with
  | var _ => exact ⟨fun _ => normal_var _, fun _ _ h => nomatch h⟩
  | lam b ih =>
    refine ⟨fun hn => ?_, fun h => False.elim (h b rfl)⟩
    rintro ⟨_, s⟩; cases s with
    | body s' => exact (ih (d + 1)).1 (fun ⟨u, hu⟩ => hn ⟨lam u, .body hu⟩) ⟨_, s'⟩
  | app f a ihf iha =>
    refine ⟨fun hn => ?_, fun _ _ h => nomatch h⟩
    have hnf : Normal f := fun ⟨u, hu⟩ => hn ⟨app u a, .left hu⟩
    have hna : Normal a := fun ⟨u, hu⟩ => hn ⟨app f u, .right hu⟩
    have hnl : ∀ b, f ≠ lam b := fun b heq => hn ⟨subst 0 a b, heq ▸ .root⟩
    exact neutral_app ((ihf d).1 hnf) ((ihf d).2 hnl) ((iha d).1 hna)
def appList (u : Term) : List Term → Term
  | [] => u
  | a :: as => appList (app u a) as
theorem appList_append (u : Term) (xs ys : List Term) :
    appList u (xs ++ ys) = appList (appList u xs) ys := by
  induction xs generalizing u with | nil => rfl | cons a _ ih => exact ih (app u a)
theorem steps_appList {u v : Term} (h : Steps u v) (xs : List Term) :
    Steps (appList u xs) (appList v xs) := by
  induction xs generalizing u v with
  | nil => exact h
  | cons a _ ih => exact ih (h.context (fun g => app g a) Beta.left)
theorem subst_appList (d : Nat) (a u : Term) (xs : List Term) :
    subst d a (appList u xs) = appList (subst d a u) (xs.map (subst d a)) := by
  induction xs generalizing u with
  | nil => rfl
  | cons _ _ ih => simp only [appList, List.map_cons, ih, subst]
def repeatList (xs : List Term) : Nat → List Term
  | 0 => []
  | n + 1 => repeatList xs n ++ xs
theorem repeatList_cons (xs : List Term) (n : Nat) :
    repeatList xs (n + 1) = xs ++ repeatList xs n := by
  induction n with
  | zero => simp [repeatList]
  | succ _ ih => rw [repeatList, ih, List.append_assoc, ← repeatList, ih]
theorem replicate_add {α} (a b : Nat) (x : α) :
    List.replicate (a + b) x = List.replicate a x ++ List.replicate b x := by
  induction a with
  | zero => simp
  | succ _ ih => rw [Nat.succ_add, List.replicate_succ, List.replicate_succ, ih]; rfl
theorem repeatList_add (xs : List Term) (m n : Nat) :
    repeatList xs (m + n) = repeatList xs m ++ repeatList xs n := by
  induction n with
  | zero => simp [repeatList]
  | succ n ih => rw [Nat.add_succ]; simp only [repeatList, ih, List.append_assoc]
theorem map_subst_closed {xs : List Term} (h : ∀ x ∈ xs, ∀ a, subst 0 a x = x) (a : Term) :
    xs.map (subst 0 a) = xs := by
  induction xs with
  | nil => rfl
  | cons x xt ih =>
    simp only [List.map_cons, h x (List.mem_cons_self ..) a,
      ih (fun y hy => h y (List.mem_cons_of_mem _ hy))]
theorem iter_pusher (xs : List Term) (hcl : ∀ x ∈ xs, ∀ a, subst 0 a x = x) (n : Nat) (u : Term) :
    Steps (iter n (lam (appList (var 0) xs)) u) (appList u (repeatList xs n)) := by
  induction n with
  | zero => exact .refl
  | succ n ih =>
    refine (ih.context (app (lam (appList (var 0) xs))) Beta.right).trans ?_
    apply Steps.next Beta.root
    rw [subst_appList, map_subst_closed hcl, subst]
    simp only [Nat.lt_irrefl, ↓reduceIte, repeatList, appList_append]
    exact .refl

-- ============================================================================
-- 2. Pure-Beta Decorated Church Numerals (`DecNum`, `≤ 16 * (n + 2)^2`)
-- ============================================================================

inductive DecTerm : Bool → Nat → Nat → Term → Prop where
  | base (k : Nat) : DecTerm false k 0 (var k)
  | step {b k n u} : DecTerm b k n u → DecTerm false k (n + 1) (app (var (k + 1)) u)
  | exp {k n u} : DecTerm false k n u → DecTerm true k n (lam (app (lift 0 u) (var 0)))
def DecNum (n : Nat) (t : Term) : Prop := ∃ b u, DecTerm b 0 n u ∧ t = lam (lam u)
theorem DecTerm.normal_neutral {b k n u} (h : DecTerm b k n u) :
    Normal u ∧ (b = false → ∀ m, u ≠ lam m) := by
  induction h with
  | base _ => exact ⟨normal_var _, fun _ _ eq => nomatch eq⟩
  | step _ ih =>
    exact ⟨neutral_app (normal_var _) (fun _ eq => nomatch eq) ih.1, fun _ _ eq => nomatch eq⟩
  | @exp _ _ u _ ih =>
    refine ⟨?_, fun hb => by cases hb⟩
    rintro ⟨_, s⟩; cases s with
    | body s' =>
      have hl := normal_lift_iff 0 u
      exact neutral_app (hl.1 ih.1) (hl.2 (ih.2 rfl)) (normal_var 0) ⟨_, s'⟩
theorem DecNum.normal {n t} (h : DecNum n t) : Normal t := by
  obtain ⟨_, _, hd, rfl⟩ := h
  rintro ⟨_, s⟩; cases s with | body s1 => cases s1 with | body s2 => exact hd.normal_neutral.1 ⟨_, s2⟩
theorem DecTerm.varCount_le {b k n u} (h : DecTerm b k n u) :
    varCount u ≤ 2 * n + 1 + if b then 1 else 0 := by
  induction h with
  | base _ => simp [varCount]
  | step _ ih => simp only [varCount]; cases ‹Bool› <;> simp at ih ⊢ <;> omega
  | exp _ ih => simp only [varCount, varCount_lift, Bool.false_eq_true, ↓reduceIte] at ih ⊢; omega
theorem DecTerm.blcBits_zero_le {b n u} (h : DecTerm b 0 n u) :
    blcBits u ≤ n * n + (if b then 15 else 13) * n + (if b then 16 else 9) := by
  generalize hk : (0 : Nat) = k at h
  induction h with
  | base _ => subst hk; simp [blcBits]
  | @step b' _ n' _ _ ih =>
    subst hk; have ih' := ih rfl
    have hsq : (n' + 1) * (n' + 1) = n' * n' + 2 * n' + 1 := by
      rw [Nat.add_mul, Nat.mul_add]; omega
    simp only [blcBits]
    cases b' <;> simp at ih' ⊢ <;> omega
  | @exp _ _ u hsub ih =>
    subst hk; have ih' := ih rfl
    have hvc := hsub.varCount_le; have hfc := freeCount_le_varCount 0 u
    simp only [blcBits, blcBits_lift, Bool.false_eq_true, ↓reduceIte] at ih' hvc ⊢; omega
theorem DecNum.blcBits_le {n t} (h : DecNum n t) : blcBits t ≤ 16 * (n + 2) * (n + 2) := by
  obtain ⟨b, u, hd, rfl⟩ := h
  have hu := hd.blcBits_zero_le
  have h1 : 16 * (n + 2) * (n + 2) = 16 * (n * n) + 64 * n + 64 := by
    rw [Nat.mul_add 16 n 2, Nat.add_mul, Nat.mul_add, Nat.mul_add, ← Nat.mul_assoc]; omega
  simp only [blcBits]
  cases b <;> simp at hu <;> omega
theorem DecNum.of_num (n : Nat) : DecNum n (num n) := by
  refine ⟨false, iter n (var 1) (var 0), ?_, rfl⟩
  induction n with | zero => exact .base 0 | succ _ ih => exact .step ih

-- ============================================================================
-- 3. Pure-Beta Even-Block Iterators (`pre` and `post`) and `BB_λ(43)`
-- ============================================================================

def H : Nat → Nat | 0 => 1 | r + 1 => 2 ^ H r
def pent2 : Nat → Nat | 0 => 1 | n + 1 => H (pent2 n)
def hex2 : Nat → Nat | 0 => 1 | n + 1 => pent2 (hex2 n)
theorem H_succ (r : Nat) : H (r + 1) = 2 ^ H r := rfl
theorem pent2_succ (n : Nat) : pent2 (n + 1) = H (pent2 n) := rfl
theorem hex2_succ (n : Nat) : hex2 (n + 1) = pent2 (hex2 n) := rfl
def iterFn (f : Nat → Nat) : Nat → Nat → Nat
  | 0, x => x
  | n + 1, x => f (iterFn f n x)
theorem iterFn_mono {f : Nat → Nat} (hf : ∀ a b, a ≤ b → f a ≤ f b) (n : Nat) {a b : Nat}
    (h : a ≤ b) : iterFn f n a ≤ iterFn f n b := by
  induction n with | zero => exact h | succ _ ih => exact hf _ _ ih
theorem pow2_ge_succ (n : Nat) : n + 1 ≤ 2 ^ n := by
  induction n with
  | zero => decide
  | succ n ih => rw [Nat.pow_succ]; omega
theorem two_mul_le_pow2 : ∀ n, 2 ≤ n → 2 * n ≤ 2 ^ n
  | 0, h => by omega
  | 1, h => by omega
  | 2, _ => by decide
  | n + 3, _ => by have := two_mul_le_pow2 (n + 2) (by omega); rw [Nat.pow_succ]; omega
theorem H_mono {a b : Nat} (h : a ≤ b) : H a ≤ H b := by
  induction h with
  | refl => exact Nat.le_refl _
  | @step m _ ih =>
    have h1 : H m + 1 ≤ 2 ^ H m := pow2_ge_succ (H m)
    exact Nat.le_trans ih (show H m ≤ 2 ^ H m by omega)
theorem H_strict_mono {a b : Nat} (h : a < b) : H a < H b :=
  Nat.lt_of_lt_of_le (show H a < 2 ^ H a by have := pow2_ge_succ (H a); omega) (H_mono h)
theorem H_pos (r : Nat) : 0 < H r := by
  cases r with | zero => decide | succ _ => exact Nat.pow_pos (by decide)
theorem id_lt_H (x : Nat) : x < H x := by
  induction x with
  | zero => decide
  | succ x ih => have := pow2_ge_succ (H x); unfold H; omega
theorem two_mul_le_H {x : Nat} (hx : 2 ≤ x) : 2 * x ≤ H x := by
  cases x with
  | zero => omega
  | succ y =>
    have h1 := two_mul_le_pow2 (n := y + 1) hx
    have h2 : 2 ^ (y + 1) ≤ 2 ^ H y := Nat.pow_le_pow_right (by decide) (id_lt_H y)
    exact Nat.le_trans h1 h2
theorem H_even {r : Nat} (hr : 1 ≤ r) : 2 ∣ H r := by
  cases r with
  | zero => omega
  | succ r =>
    unfold H; have hp := H_pos r
    cases h : H r with | zero => omega | succ m => rw [Nat.pow_succ]; exact ⟨2 ^ m, by omega⟩
theorem iterPow2_two (r : Nat) : iterFn (fun x => 2 ^ x) r 2 = H (r + 1) := by
  induction r with | zero => decide | succ _ ih => simp only [iterFn, H, ih]
theorem appList_rep_num (k r a : Nat) (hk : 0 < k) (ha : 0 < a) :
    Steps (appList (num a) (List.replicate r (num k))) (num (iterFn (fun x => k ^ x) r a)) := by
  induction r with
  | zero => exact .refl
  | succ r ih =>
    rw [List.replicate_succ', appList_append]
    have hpos : 0 < iterFn (fun x => k ^ x) r a := by
      clear ih; induction r with | zero => exact ha | succ _ _ => exact Nat.pow_pos hk
    exact (steps_appList ih [num k]).trans (exp k _ hpos)
-- ---- EvenBlock `pre`: `F_k = λx. x (λy. y c_k x)` for even `k ≥ 2` ----
def Tpre (k : Nat) (x : Term) : Term := lam (app (app (var 0) (num k)) (lift 0 x))
def Fpre (k : Nat) : Term := lam (app (var 0) (lam (app (app (var 0) (num k)) (var 1))))
theorem lift_Fpre (k d : Nat) : lift d (Fpre k) = Fpre k := by simp [Fpre, lift, lift_num]
theorem subst_Fpre (k d : Nat) (t : Term) : subst d t (Fpre k) = Fpre k := by simp [Fpre, subst, subst_num]
theorem apply_Fpre (k : Nat) (x : Term) : Steps (app (Fpre k) x) (app x (Tpre k x)) := by
  apply Steps.next Beta.root; simp [Tpre, subst, subst_num]; exact .refl
theorem apply_Tpre (k : Nat) (x y : Term) : Steps (app (Tpre k x) y) (app (app y (num k)) x) := by
  apply Steps.next Beta.root; simp [subst, subst_num, sub_lift]; exact .refl
def Bpre (k n x : Nat) : Nat := n ^ (k ^ x)
def Spre (k n : Nat) : Nat := iterFn (Bpre k n) (k ^ k * n + n - 1) n
def Gpre (k t : Nat) : Nat := iterFn (Spre k) (t / 2) k
theorem Bpre_pos {k n x : Nat} (hn : 0 < n) : 0 < Bpre k n x := Nat.pow_pos hn
theorem Bpre_even {k n x : Nat} (hk : 0 < k) (hn : 2 ∣ n) : 2 ∣ Bpre k n x := by
  obtain ⟨m, rfl⟩ := hn; have hp := Nat.pow_pos (a := k) (n := x) hk
  cases h : k ^ x with
  | zero => omega
  | succ p => unfold Bpre; rw [h, Nat.pow_succ]; exact ⟨(2 * m) ^ p * m, by rw [Nat.mul_left_comm]⟩
theorem Spre_pos {k n : Nat} (hn : 0 < n) : 0 < Spre k n := by
  unfold Spre; generalize k ^ k * n + n - 1 = m; cases m with | zero => exact hn | succ _ => exact Bpre_pos hn
theorem Spre_even {k n : Nat} (hk : 0 < k) (hn : 2 ∣ n) : 2 ∣ Spre k n := by
  unfold Spre; generalize k ^ k * n + n - 1 = m; cases m with | zero => exact hn | succ _ => exact Bpre_even hk hn
theorem Gpre_even {k t : Nat} (hk : 0 < k) (he : 2 ∣ k) : 2 ∣ Gpre k t := by
  unfold Gpre; generalize t / 2 = m; induction m with | zero => exact he | succ _ ih => exact Spre_even hk ih
def Upre (k : Nat) : Nat → Term
  | 0 => var 0
  | i + 1 => app (Upre k i) (lam (app (app (var 0) (num k)) (lift 0 (Upre k i))))
theorem iter_Fpre_Upre (k n : Nat) : Steps (iter n (Fpre k) (var 0)) (Upre k n) := by
  induction n with
  | zero => exact .refl
  | succ _ ih => exact (ih.context (app (Fpre k)) Beta.right).trans (apply_Fpre k _)
theorem normal_neutral_Upre (k n : Nat) : Normal (Upre k n) ∧ ∀ b, Upre k n ≠ lam b := by
  induction n with
  | zero => exact ⟨normal_var 0, fun _ eq => nomatch eq⟩
  | succ n ih =>
    refine ⟨neutral_app ih.1 ih.2 ?_, fun _ eq => nomatch eq⟩
    rintro ⟨_, s⟩; cases s with
    | body s' =>
      have h1 := neutral_app (normal_var 0) (fun _ eq => nomatch eq) (normal k)
      exact neutral_app h1 (fun _ eq => nomatch eq) ((normal_lift_iff 0 _).1 ih.1) ⟨_, s'⟩
theorem normal_lam_Upre (k n : Nat) : Normal (lam (Upre k n)) := by
  rintro ⟨_, s⟩; cases s with | body s' => exact (normal_neutral_Upre k n).1 ⟨_, s'⟩
theorem freeCount_Upre (k n : Nat) : freeCount 0 (Upre k n) = 2 ^ n := by
  induction n with
  | zero => rfl
  | succ _ ih =>
    simp only [Upre, freeCount, freeCount_num, freeCount_lift_succ, ih, Nat.pow_succ,
      Nat.zero_lt_succ, ↓reduceIte]; omega
theorem blcBits_Upre2_eq (n : Nat) : 2 * (blcBits (Upre 2 n) + 26) = (n + 56) * 2 ^ n := by
  induction n with
  | zero => decide
  | succ n ih =>
    have h2 : blcBits (num 2) = 16 := blcBits_num 2
    have hfc := freeCount_Upre 2 n
    simp only [Upre, blcBits, blcBits_lift, h2, hfc, Nat.pow_succ]
    have h1 : (n + 1 + 56) * (2 ^ n * 2) = (n + 56) * 2 ^ n * 2 + 2 ^ n * 2 := by
      rw [show n + 1 + 56 = (n + 56) + 1 by omega, Nat.add_mul, Nat.one_mul, Nat.mul_assoc]
    omega
theorem blcBits_lam_Upre2 {M : Nat} (hM : 1 ≤ M) :
    blcBits (lam (Upre 2 M)) = (M + 56) * 2 ^ (M - 1) - 24 := by
  have h := blcBits_Upre2_eq M
  have hp : 2 ^ M = 2 * 2 ^ (M - 1) := by
    cases M with | zero => omega | succ m => simp [Nat.pow_succ, Nat.mul_comm]
  rw [hp] at h
  have hdiv : 2 * (blcBits (Upre 2 M) + 26) = 2 * ((M + 56) * 2 ^ (M - 1)) := by
    rw [h, Nat.mul_left_comm]
  simp only [blcBits]; omega
theorem appList_pairs_num (k n r x : Nat) (hk : 0 < k) (hn : 0 < n) (hx : 0 < x) :
    Steps (appList (num x) (repeatList [num k, num n] r)) (num (iterFn (Bpre k n) r x)) := by
  induction r with
  | zero => exact .refl
  | succ r ih =>
    rw [repeatList, appList_append]
    have hpos : 0 < iterFn (Bpre k n) r x := by
      clear ih; cases r with | zero => exact hx | succ _ => exact Bpre_pos hn
    exact (steps_appList ih [num k, num n]).trans (pair (exp k _ hpos) .refl (Nat.pow_pos hk))
def Ppre (k n : Nat) : Term := lam (appList (var 0) (repeatList [num k, num n] n))
theorem closed_repeatList_nums (k n r : Nat) :
    ∀ x ∈ repeatList [num k, num n] r, ∀ a, subst 0 a x = x := by
  induction r with
  | zero => intro _ hx; cases hx
  | succ _ ih =>
    intro x hx a; rw [repeatList, List.mem_append] at hx
    rcases hx with hx | hx
    · exact ih x hx a
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl <;> exact subst_num _ _ a
theorem apply_Fpre_num (k n : Nat) : Steps (app (Fpre k) (num n)) (Ppre k n) := by
  refine (apply_Fpre k (num n)).trans ((apply_num n (Tpre k (num n))).trans ?_)
  have hT : lift 0 (Tpre k (num n)) = lam (appList (var 0) [num k, num n]) := by
    simp [Tpre, lift, lift_num, appList]
  rw [hT]
  have hcl : ∀ x ∈ ([num k, num n] : List Term), ∀ a, subst 0 a x = x := by
    intro x hx a; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl <;> exact subst_num _ _ a
  exact (iter_pusher [num k, num n] hcl n (var 0)).context lam Beta.body
theorem apply_Fpre_two (k n : Nat) (hk : 0 < k) (hn : 0 < n) :
    Steps (app (Fpre k) (app (Fpre k) (num n))) (num (Spre k n)) := by
  refine ((apply_Fpre_num k n).context (app (Fpre k)) Beta.right).trans ((apply_Fpre k (Ppre k n)).trans ?_)
  apply Steps.next Beta.root
  rw [subst_appList, map_subst_closed (closed_repeatList_nums k n n), subst]
  simp only [Nat.lt_irrefl, ↓reduceIte]
  cases n with
  | zero => omega
  | succ m =>
    rw [repeatList_cons, appList_append]
    have hhead : Steps (appList (Tpre k (Ppre k (m + 1))) [num k, num (m + 1)])
        (appList (num (m + 1)) (repeatList [num k, num (m + 1)] (k ^ k * (m + 1)))) := by
      have h1 := (apply_Tpre k (Ppre k (m + 1)) (num k)).context (fun g => app g (num (m + 1))) Beta.left
      have h2 := ((exp k k hk).context (fun g => app g (Ppre k (m + 1))) Beta.left).context
        (fun g => app g (num (m + 1))) Beta.left
      have h3 := apply_both (k ^ k) (Ppre k (m + 1)) (num (m + 1))
      have h4 := iter_pusher (repeatList [num k, num (m + 1)] (m + 1))
        (closed_repeatList_nums k (m + 1) (m + 1)) (k ^ k) (num (m + 1))
      have hrep : repeatList (repeatList [num k, num (m + 1)] (m + 1)) (k ^ k) =
          repeatList [num k, num (m + 1)] (k ^ k * (m + 1)) := by
        generalize k ^ k = c; induction c with
        | zero => rw [Nat.zero_mul]; rfl
        | succ _ ihc => rw [repeatList, ihc, Nat.succ_mul, ← repeatList_add]
      rw [hrep] at h4
      exact h1.trans (h2.trans (h3.trans h4))
    refine (steps_appList hhead _).trans ?_
    rw [← appList_append, ← repeatList_add, show k ^ k * (m + 1) + m = k ^ k * (m + 1) + (m + 1) - 1 by omega]
    exact appList_pairs_num k (m + 1) _ (m + 1) hk (Nat.succ_pos m) (Nat.succ_pos m)
theorem apply_even_Fpre_D (k t : Nat) (hk : 0 < k) :
    Steps (app (app (num (2 * t)) (Fpre k)) (num k)) (num (iterFn (Spre k) t k)) := by
  refine (apply_both (2 * t) (Fpre k) (num k)).trans ?_
  induction t with
  | zero => exact .refl
  | succ t ih =>
    rw [show 2 * (t + 1) = 2 * t + 2 by omega, iter, iter]
    have hpos : 0 < iterFn (Spre k) t k := by
      clear ih; induction t with | zero => exact hk | succ _ ihp => exact Spre_pos ihp
    exact ((ih.context (app (Fpre k)) Beta.right).context (app (Fpre k)) Beta.right).trans
      (apply_Fpre_two k _ hk hpos)
def GpreIter (k : Nat) : Nat → Nat → Nat | 0, a => a | r + 1, a => Gpre k (GpreIter k r a)
def Mpre (k : Nat) : Nat := GpreIter k (k ^ k - 2) (iterFn (fun x => k ^ x) (4 * k - 1) k)
theorem GpreIter_even {k r a : Nat} (hk : 0 < k) (he : 2 ∣ k) (ha : 2 ∣ a) : 2 ∣ GpreIter k r a := by
  induction r with | zero => exact ha | succ _ _ => exact Gpre_even hk he
theorem appList_FD_pairs (k r a : Nat) (hk : 0 < k) (he : 2 ∣ k) (ha : 2 ∣ a) :
    Steps (appList (num a) (repeatList [Fpre k, num k] r)) (num (GpreIter k r a)) := by
  induction r with
  | zero => exact .refl
  | succ r ih =>
    rw [repeatList, appList_append]
    refine (steps_appList ih [Fpre k, num k]).trans ?_
    simp only [appList, GpreIter]
    obtain ⟨t, ht⟩ := GpreIter_even (r := r) hk he ha
    have hdiv : GpreIter k r a / 2 = t := by omega
    rw [ht]; simpa [Gpre, hdiv, ht] using apply_even_Fpre_D k t hk
theorem Fpre_self_normal (k : Nat) (hk : 2 ≤ k) (he : 2 ∣ k) :
    Steps (app (Fpre k) (Fpre k)) (lam (Upre k (Mpre k))) := by
  have hkpos : 0 < k := by omega
  have hc4 : 4 ≤ k ^ k :=
    Nat.le_trans (Nat.pow_le_pow_left hk 2) (Nat.pow_le_pow_right hkpos hk)
  have h1 : Steps (app (Fpre k) (Fpre k)) (appList (Fpre k) (repeatList [num k, Fpre k] (k ^ k))) := by
    refine (apply_Fpre k (Fpre k)).trans ((apply_Fpre k (Tpre k (Fpre k))).trans
      ((apply_Tpre k (Fpre k) (Tpre k (Tpre k (Fpre k)))).trans ?_))
    have ha := (apply_Tpre k (Tpre k (Fpre k)) (num k)).context (fun g => app g (Fpre k)) Beta.left
    have hb := ((exp k k hkpos).context (fun g => app g (Tpre k (Fpre k))) Beta.left).context
      (fun g => app g (Fpre k)) Beta.left
    have hc := apply_both (k ^ k) (Tpre k (Fpre k)) (Fpre k)
    have hT : Tpre k (Fpre k) = lam (appList (var 0) [num k, Fpre k]) := by
      simp [Tpre, lift_Fpre, appList]
    have hcl : ∀ x ∈ ([num k, Fpre k] : List Term), ∀ a, subst 0 a x = x := by
      intro x hx a; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl; exact subst_num _ _ a; exact subst_Fpre _ _ a
    have hit := iter_pusher [num k, Fpre k] hcl (k ^ k) (Fpre k)
    rw [← hT] at hit
    exact ha.trans (hb.trans (hc.trans hit))
  have hrep_split : repeatList [num k, Fpre k] (k ^ k) =
      [num k, Fpre k, num k] ++ repeatList [Fpre k, num k] (k ^ k - 2) ++ [Fpre k] := by
    have hlem : ∀ r, repeatList [num k, Fpre k] (r + 1) =
        [num k] ++ repeatList [Fpre k, num k] r ++ [Fpre k] := fun r => by
      induction r with | zero => rfl | succ _ ih => rw [repeatList, ih, repeatList]; simp [List.append_assoc]
    rw [show k ^ k = ((k ^ k - 2) + 1) + 1 by omega, hlem, repeatList_cons]; simp
  rw [hrep_split, appList_append, appList_append] at h1
  have h2 : Steps (appList (Fpre k) [num k, Fpre k, num k])
      (num (iterFn (fun x => k ^ x) (4 * k - 1) k)) := by
    simp only [appList]
    have hrep_eq : repeatList [num k, num k] k = List.replicate (2 * k) (num k) := by
      suffices ∀ j, repeatList [num k, num k] j = List.replicate (2 * j) (num k) from this k
      intro j; induction j with
      | zero => rfl
      | succ j ih =>
        rw [repeatList, ih, show 2 * (j + 1) = 2 * j + 2 by omega,
          List.replicate_succ', List.replicate_succ', List.append_assoc]; rfl
    have hFD : Steps (app (Fpre k) (num k)) (lam (appList (var 0) (List.replicate (2 * k) (num k)))) := by
      have := apply_Fpre_num k k; rwa [Ppre, hrep_eq] at this
    have hFDF : Steps (app (app (Fpre k) (num k)) (Fpre k))
        (appList (Fpre k) (List.replicate (2 * k) (num k))) := by
      refine (hFD.context (fun g => app g (Fpre k)) Beta.left).trans (.next .root ?_)
      rw [subst_appList, subst, List.map_replicate, subst_num]; exact .refl
    refine (hFDF.context (fun g => app g (num k)) Beta.left).trans ?_
    have h2k_s : List.replicate (2 * k) (num k) =
        [num k] ++ ([num k] ++ List.replicate (2 * k - 2) (num k)) := by
      have hlen : 2 * k = (2 * k - 2) + 2 := by omega
      rw [hlen, List.replicate_succ, List.replicate_succ]; rfl
    rw [h2k_s, appList_append, appList_append]
    have hnext : Steps (appList (appList (Fpre k) [num k]) [num k])
        (appList (num k) (List.replicate (2 * k) (num k))) := by
      refine (steps_appList hFD [num k]).trans (.next .root ?_)
      rw [subst_appList, subst, List.map_replicate, subst_num]; exact .refl
    refine ((steps_appList hnext _).context (fun g => app g (num k)) Beta.left).trans ?_
    have htail : app (appList (appList (num k) (List.replicate (2 * k) (num k))) (List.replicate (2 * k - 2) (num k))) (num k) =
        appList (num k) (List.replicate (4 * k - 1) (num k)) := by
      rw [← appList_append, ← replicate_add]
      have : app (appList (num k) (List.replicate (2 * k + (2 * k - 2)) (num k))) (num k) =
          appList (num k) (List.replicate (2 * k + (2 * k - 2)) (num k) ++ [num k]) := by rw [appList_append]; rfl
      rw [this, ← List.replicate_succ', show 2 * k + (2 * k - 2) + 1 = 4 * k - 1 by omega]
    rw [htail]; exact appList_rep_num k (4 * k - 1) k hkpos hkpos
  have ha_even : 2 ∣ iterFn (fun x => k ^ x) (4 * k - 1) k := by
    generalize 4 * k - 1 = m; induction m with
    | zero => exact he
    | succ m _ =>
      obtain ⟨q, hq⟩ := he
      have hp : 0 < iterFn (fun x => k ^ x) m k := by
        induction m with | zero => exact hkpos | succ _ _ => exact Nat.pow_pos hkpos
      cases hv : iterFn (fun x => k ^ x) m k with
      | zero => omega
      | succ p => rw [iterFn, hv, Nat.pow_succ, hq]; exact ⟨(2 * q) ^ p * q, by rw [Nat.mul_left_comm]⟩
  have h5 : Steps (app (num (Mpre k)) (Fpre k)) (lam (Upre k (Mpre k))) := by
    refine (apply_num (Mpre k) (Fpre k)).trans ?_
    rw [lift_Fpre]; exact (iter_Fpre_Upre k (Mpre k)).context lam Beta.body
  exact h1.trans ((steps_appList ((steps_appList h2 _).trans (appList_FD_pairs k _ _ hkpos he ha_even)) [Fpre k]).trans h5)
theorem delta_Fpre_normal (k : Nat) (hk : 2 ≤ k) (he : 2 ∣ k) :
    Steps (app delta (Fpre k)) (lam (Upre k (Mpre k))) :=
  (Steps.next Beta.root .refl).trans (by simpa [delta, subst] using Fpre_self_normal k hk he)
-- ---- EvenBlock `post`: `J = λx. x c_2 (λy. y x)` ----
def Qpost (x : Term) : Term := lam (app (var 0) (lift 0 x))
def Jpost : Term := lam (app (app (var 0) (num 2)) (lam (app (var 0) (var 1))))
def P4 : Term := lam (appList (var 0) (List.replicate 4 (num 2)))
theorem lift_P4 (d : Nat) : lift d P4 = P4 := by simp [P4, appList, lift, lift_num]
theorem subst_P4 (d : Nat) (t : Term) : subst d t P4 = P4 := by simp [P4, appList, subst, subst_num]
theorem apply_Jpost (x : Term) : Steps (app Jpost x) (app (app x (num 2)) (Qpost x)) := by
  apply Steps.next Beta.root; simp [Qpost, subst, subst_num]; exact .refl
theorem apply_Qpost (x y : Term) : Steps (app (Qpost x) y) (app y x) := by
  apply Steps.next Beta.root; simp [subst, sub_lift]; exact .refl
theorem apply_Jpost_D : Steps (app Jpost (num 2)) P4 := by
  refine (apply_Jpost (num 2)).trans (((exp 2 2 (by decide)).context (fun g => app g (Qpost (num 2))) Beta.left).trans ?_)
  refine (apply_num 4 (Qpost (num 2))).trans ?_
  have hq : lift 0 (Qpost (num 2)) = lam (appList (var 0) [num 2]) := by simp [Qpost, lift, lift_num, appList]
  rw [hq]
  have hcl : ∀ x ∈ ([num 2] : List Term), ∀ a, subst 0 a x = x := by
    intro x hx a; simp at hx; subst hx; exact subst_num _ _ a
  exact (iter_pusher [num 2] hcl 4 (var 0)).context lam Beta.body
def Rpost (x : Nat) : Nat := H (4 * x + 4)
noncomputable def Ypost : Nat := iterFn Rpost (H 5 / 2) 2
theorem P4_pair (x : Nat) (hx : 1 ≤ x) : Steps (app (app (num x) P4) P4) (num (Rpost x)) := by
  refine (apply_both x P4 P4).trans ?_
  have hcl : ∀ t ∈ List.replicate 4 (num 2), ∀ a, subst 0 a t = t := by
    intro t ht a; simp at ht; obtain ⟨_, rfl⟩ := ht; exact subst_num _ _ a
  have h1 := iter_pusher (List.replicate 4 (num 2)) hcl x P4
  have hrep : repeatList (List.replicate 4 (num 2)) x = List.replicate (4 * x) (num 2) := by
    clear h1 hcl hx; induction x with
    | zero => rfl | succ x ih => rw [Nat.mul_succ, repeatList, ih, ← replicate_add]
  rw [hrep] at h1
  refine h1.trans ?_
  have h4x : List.replicate (4 * x) (num 2) = [num 2] ++ List.replicate (4 * x - 1) (num 2) := by
    cases h : 4 * x with | zero => omega | succ _ => simp [List.replicate_succ]
  rw [h4x, appList_append]
  have hhead : Steps (appList P4 [num 2]) (appList (num 2) (List.replicate 4 (num 2))) := by
    apply Steps.next Beta.root; rw [subst_appList, subst, List.map_replicate, subst_num]; exact .refl
  refine (steps_appList hhead _).trans ?_
  rw [← appList_append, ← replicate_add, show 4 + (4 * x - 1) = 4 * x + 3 by omega]
  simpa [iterPow2_two, Rpost] using appList_rep_num 2 (4 * x + 3) 2 (by decide) (by decide)
theorem appList_P4_pairs (t a : Nat) (ha : 1 ≤ a) :
    Steps (appList (num a) (List.replicate (2 * t) P4)) (num (iterFn Rpost t a)) := by
  induction t with
  | zero => exact .refl
  | succ t ih =>
    have h2t : List.replicate (2 * (t + 1)) P4 = List.replicate (2 * t) P4 ++ [P4, P4] := by
      rw [show 2 * (t + 1) = 2 * t + 2 by omega, List.replicate_succ', List.replicate_succ', List.append_assoc]; rfl
    rw [h2t, appList_append]
    have hpos : 1 ≤ iterFn Rpost t a := by
      clear ih h2t; cases t with | zero => exact ha | succ _ => exact H_pos _
    exact (steps_appList ih [P4, P4]).trans (P4_pair _ hpos)
theorem Jpost_self_normal : Steps (app Jpost Jpost) (num (2 ^ Ypost)) := by
  have h1 : Steps (app Jpost Jpost) (app (appList (num 2) (List.replicate (H 5) P4)) (num 2)) := by
    refine (apply_Jpost Jpost).trans ((apply_Jpost_D.context (fun g => app g (Qpost Jpost)) Beta.left).trans ?_)
    apply Steps.next Beta.root
    rw [subst_appList, subst, List.map_replicate, subst_num]
    simp only [Nat.lt_irrefl, ↓reduceIte]
    refine (steps_appList (apply_Qpost Jpost (num 2)) (List.replicate 3 (num 2))).trans ?_
    have h2 : Steps (app (app (num 2) Jpost) (num 2)) (app Jpost P4) :=
      (apply_both 2 Jpost (num 2)).trans (apply_Jpost_D.context (app Jpost) Beta.right)
    refine (steps_appList h2 [num 2, num 2]).trans ?_
    have h4 : Steps (app Jpost P4) (app (num (H 5)) (Qpost P4)) := by
      refine (apply_Jpost P4).trans ?_
      have hp : Steps (app P4 (num 2)) (appList (num 2) (List.replicate 4 (num 2))) := by
        apply Steps.next Beta.root; rw [subst_appList, subst, List.map_replicate, subst_num]; exact .refl
      have hr : Steps (appList (num 2) (List.replicate 4 (num 2))) (num (H 5)) := by
        simpa [iterPow2_two] using appList_rep_num 2 4 2 (by decide) (by decide)
      exact (hp.trans hr).context (fun g => app g (Qpost P4)) Beta.left
    refine (steps_appList h4 [num 2, num 2]).trans ?_
    have h6 : Steps (app (app (num (H 5)) (Qpost P4)) (num 2)) (appList (num 2) (List.replicate (H 5) P4)) := by
      refine (apply_both (H 5) (Qpost P4) (num 2)).trans ?_
      have hqp : Qpost P4 = lam (appList (var 0) [P4]) := by simp [Qpost, lift_P4, appList]
      rw [hqp]
      have hcl : ∀ x ∈ ([P4] : List Term), ∀ a, subst 0 a x = x := by
        intro x hx a; simp at hx; subst hx; exact subst_P4 _ a
      have hit := iter_pusher [P4] hcl (H 5) (num 2)
      have hrr : repeatList [P4] (H 5) = List.replicate (H 5) P4 := by
        generalize H 5 = m; induction m with | zero => rfl | succ _ ih => rw [repeatList, ih, List.replicate_succ']
      rwa [hrr] at hit
    exact h6.context (fun g => app g (num 2)) Beta.left
  refine h1.trans ?_
  have he5 : 2 * (H 5 / 2) = H 5 := by obtain ⟨q, hq⟩ := H_even (r := 5) (by decide); omega
  rw [← he5]
  have hYpos : 0 < Ypost := by unfold Ypost; cases H 5 / 2 with | zero => decide | succ _ => exact H_pos _
  exact ((appList_P4_pairs (H 5 / 2) 2 (by decide)).context (fun g => app g (num 2)) Beta.left).trans (exp 2 Ypost hYpos)
theorem delta_Jpost_normal : Steps (app delta Jpost) (num (2 ^ Ypost)) :=
  (Steps.next Beta.root .refl).trans (by simpa [delta, subst] using Jpost_self_normal)
-- ---- Strict Size Separation: `BB_λ(43)` Winner > Runner-Up AND > `2^^^^4` ----
noncomputable def M43 : Nat := Mpre 2
theorem Spre2_ge_H {n : Nat} (hn : 2 ≤ n) : H (10 * n - 1) ≤ Spre 2 n := by
  have hiter : ∀ r x, iterFn (fun y => 2 ^ y) (2 * r) x ≤ iterFn (Bpre 2 n) r x := fun r x => by
    induction r with
    | zero => exact Nat.le_refl x
    | succ r ih =>
      rw [show 2 * (r + 1) = 2 * r + 2 by omega, iterFn, iterFn, iterFn]
      exact Nat.le_trans (Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_right (by decide) ih))
        (Nat.pow_le_pow_left hn _)
  unfold Spre; rw [show 2 ^ 2 * n + n - 1 = 5 * n - 1 by omega]
  have h1 := hiter (5 * n - 1) n
  have h2 : H (10 * n - 1) ≤ iterFn (fun y => 2 ^ y) (2 * (5 * n - 1)) 2 := by
    rw [iterPow2_two]; exact H_mono (by omega)
  have h3 := iterFn_mono (f := fun y => 2 ^ y) (fun _ _ hab => Nat.pow_le_pow_right (by decide) hab)
    (2 * (5 * n - 1)) hn
  exact Nat.le_trans h2 (Nat.le_trans h3 h1)
theorem Spre2_ge_two {n : Nat} (hn : 2 ≤ n) : 2 ≤ Spre 2 n := by
  have h1 : H 2 ≤ Spre 2 n := Nat.le_trans (H_mono (by omega)) (Spre2_ge_H hn)
  have h2 : H 2 = 4 := by decide
  omega
theorem iter_Spre2_ge_two (m : Nat) : 2 ≤ iterFn (Spre 2) m 2 := by
  induction m with | zero => decide | succ _ ih => exact Spre2_ge_two ih
theorem iter_Spre2_mono {a b : Nat} (h : a ≤ b) : iterFn (Spre 2) a 2 ≤ iterFn (Spre 2) b 2 := by
  induction h with
  | refl => exact Nat.le_refl _
  | @step j _ ih =>
    have hge2 := iter_Spre2_ge_two j
    have hle := Spre2_ge_H hge2
    have hlt := id_lt_H (iterFn (Spre 2) j 2)
    have hm := H_mono (a := iterFn (Spre 2) j 2) (b := 10 * iterFn (Spre 2) j 2 - 1) (by omega)
    exact Nat.le_trans ih (show iterFn (Spre 2) j 2 ≤ Spre 2 (iterFn (Spre 2) j 2) by omega)
theorem iter_Spre2_ge_pent2 (k : Nat) : pent2 (k + 1) ≤ iterFn (Spre 2) k 2 := by
  induction k with
  | zero => decide
  | succ k ih =>
    have hge2 := iter_Spre2_ge_two k
    exact Nat.le_trans (H_mono (a := pent2 (k + 1)) (b := 10 * iterFn (Spre 2) k 2 - 1) (by omega))
      (Spre2_ge_H hge2)
theorem iter_Spre2_ge_Rpost (m : Nat) : iterFn Rpost m 2 ≤ iterFn (Spre 2) m 2 := by
  induction m with
  | zero => exact Nat.le_refl 2
  | succ m ih =>
    have hge2 := iter_Spre2_ge_two m
    have hR : Rpost (iterFn Rpost m 2) ≤ Rpost (iterFn (Spre 2) m 2) := H_mono (by omega)
    have hlt : Rpost (iterFn (Spre 2) m 2) < Spre 2 (iterFn (Spre 2) m 2) :=
      Nat.lt_of_lt_of_le (H_strict_mono (by omega)) (Spre2_ge_H hge2)
    exact Nat.le_trans hR (Nat.le_of_lt hlt)
theorem iter_Spre2_ge_2m2 (m : Nat) : 2 * m + 2 ≤ iterFn (Spre 2) m 2 := by
  induction m with
  | zero => decide
  | succ m ih =>
    have hge2 : 2 ≤ iterFn (Spre 2) m 2 := by omega
    have hle := Spre2_ge_H hge2
    have hlt := id_lt_H (10 * iterFn (Spre 2) m 2 - 1)
    change 2 * (m + 1) + 2 ≤ Spre 2 (iterFn (Spre 2) m 2)
    omega
theorem M43_eq : M43 = Gpre 2 (Gpre 2 (H 8)) := by
  unfold M43 Mpre
  rw [show 2 ^ 2 - 2 = 2 by decide, show 4 * 2 - 1 = 7 by decide, iterPow2_two]
  rfl
theorem div2_step {a b : Nat} (ha : 2 ≤ a) (hab : 2 * a ≤ b) : a / 2 + 1 ≤ b / 2 := by omega
theorem half_ge {a b : Nat} (h : 2 * a ≤ b) : a ≤ b / 2 := by omega
theorem bits_gt_M {M : Nat} (hM : 1 ≤ M) : M < (M + 56) * 2 ^ (M - 1) - 24 := by
  have hmul : M + 56 ≤ (M + 56) * 2 ^ (M - 1) := Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide))
  omega
theorem pent2_pos (n : Nat) : 1 ≤ pent2 n := by
  cases n with | zero => decide | succ _ => exact H_pos _
theorem pent2_lt_succ (n : Nat) : pent2 n < pent2 (n + 1) := by
  rw [pent2_succ]; exact id_lt_H (pent2 n)
theorem iter_Spre2_step_add4 (m : Nat) :
    iterFn (Spre 2) m 2 + 4 ≤ iterFn (Spre 2) (m + 1) 2 := by
  have hge2 := iter_Spre2_ge_two m
  have hle := Spre2_ge_H hge2
  have hlt := id_lt_H (10 * iterFn (Spre 2) m 2 - 1)
  change _ ≤ Spre 2 _
  omega
theorem bb43_winner_gt_hex2_4 : hex2 4 < blcBits (lam (Upre 2 M43)) := by
  have hH8 : 8 ≤ H 8 := Nat.le_trans (by decide : 8 ≤ H 3) (H_mono (by decide : 3 ≤ 8))
  have hG1 : pent2 5 ≤ Gpre 2 (H 8) :=
    Nat.le_trans (iter_Spre2_ge_pent2 4) (iter_Spre2_mono (half_ge (show 2 * 4 ≤ H 8 from hH8)))
  have hp4_ge2 : 2 ≤ pent2 4 :=
    Nat.le_trans (by decide : 2 ≤ pent2 2)
      (Nat.le_trans (Nat.le_of_lt (pent2_lt_succ 2)) (Nat.le_of_lt (pent2_lt_succ 3)))
  have hG1_div : pent2 4 ≤ Gpre 2 (H 8) / 2 :=
    half_ge (Nat.le_trans (by rw [pent2_succ 4]; exact two_mul_le_H hp4_ge2) hG1)
  have hM_ge : pent2 (pent2 4 + 1) ≤ M43 := by
    rw [M43_eq]; exact Nat.le_trans (iter_Spre2_ge_pent2 (pent2 4)) (iter_Spre2_mono hG1_div)
  have hhex4 : hex2 4 = pent2 (pent2 4) := by
    have h2 : hex2 2 = 4 := by decide
    rw [hex2_succ 3, hex2_succ 2, h2]
  have hM_gt : hex2 4 < M43 := by rw [hhex4]; exact Nat.lt_of_lt_of_le (pent2_lt_succ (pent2 4)) hM_ge
  have hM1 : 1 ≤ M43 := Nat.le_trans (by rw [hhex4]; exact pent2_pos _) (Nat.le_of_lt hM_gt)
  rw [blcBits_lam_Upre2 hM1]
  exact Nat.lt_trans hM_gt (bits_gt_M hM1)
theorem bb43_winner_beats_runner_up :
    blcBits (num (2 ^ Ypost)) < blcBits (lam (Upre 2 M43)) := by
  have hH5_ge2 : 2 ≤ H 5 := Nat.le_trans (by decide : 2 ≤ H 2) (H_mono (by decide : 2 ≤ 5))
  have h6_ge : 2 * H 5 ≤ H 6 := by rw [H_succ 5]; exact two_mul_le_pow2 (H 5) hH5_ge2
  have hH58 : H 5 / 2 + 1 ≤ H 8 / 2 := div2_step hH5_ge2 (Nat.le_trans h6_ge (H_mono (by decide : 6 ≤ 8)))
  have hY_le : Ypost ≤ iterFn (Spre 2) (H 5 / 2) 2 := iter_Spre2_ge_Rpost (H 5 / 2)
  have hG1_ge : Ypost + 4 ≤ Gpre 2 (H 8) :=
    Nat.le_trans (Nat.add_le_add_right hY_le 4)
      (Nat.le_trans (iter_Spre2_step_add4 (H 5 / 2)) (iter_Spre2_mono hH58))
  have hG1_le_M : Gpre 2 (H 8) ≤ M43 := by
    rw [M43_eq]
    have hstep := iter_Spre2_ge_2m2 (Gpre 2 (H 8) / 2)
    have : ∀ x, x ≤ 2 * (x / 2) + 2 := fun x => by omega
    exact Nat.le_trans (this (Gpre 2 (H 8))) hstep
  have hM_ge : Ypost + 4 ≤ M43 := Nat.le_trans hG1_ge hG1_le_M
  have hM1 : 1 ≤ M43 := Nat.le_trans (by decide : 1 ≤ 4) (Nat.le_trans (Nat.le_add_left 4 Ypost) hM_ge)
  rw [blcBits_num, blcBits_lam_Upre2 hM1]
  have hfin : ∀ y m, y + 4 ≤ m → 5 * 2 ^ y + 6 < (m + 56) * 2 ^ (m - 1) - 24 := fun y m hym => by
    have hpow : 2 ^ y ≤ 2 ^ (m - 1) := Nat.pow_le_pow_right (by decide) (by omega)
    have h2y : 1 ≤ 2 ^ y := Nat.pow_pos (by decide)
    have h56 : 56 * 2 ^ (m - 1) ≤ (m + 56) * 2 ^ (m - 1) := Nat.mul_le_mul_right _ (by omega)
    omega
  exact hfin Ypost M43 hM_ge

-- ============================================================================
-- 4. Pure-Beta `Joined`-Based `IterateClasses` Soundness Lemmas
-- ============================================================================

def BetaConv (t u : Term) : Prop := ∃ v, Steps t v ∧ Steps u v
theorem BetaConv.refl (t : Term) : BetaConv t t := ⟨t, .refl, .refl⟩
theorem BetaConv.symm {t u} (h : BetaConv t u) : BetaConv u t := by obtain ⟨v, p, q⟩ := h; exact ⟨v, q, p⟩
theorem BetaConv.trans {t u w} (h1 : BetaConv t u) (h2 : BetaConv u w) : BetaConv t w := by
  obtain ⟨_, p1, q1⟩ := h1; obtain ⟨_, p2, q2⟩ := h2
  obtain ⟨z, s1, s2⟩ := confluence q1 p2; exact ⟨z, p1.trans s1, q2.trans s2⟩
theorem BetaConv.of_steps {t u} (h : Steps t u) : BetaConv t u := ⟨u, h, .refl⟩
theorem BetaConv.of_joined {n m t u} (hj : Limb.Links.Joined n m)
    (hn : decode n = some t) (hm : decode m = some u) : BetaConv t u := by
  obtain ⟨_, _, v, a, b, p, q⟩ := hj
  obtain rfl := Option.some.inj (hn.symm.trans a)
  obtain rfl := Option.some.inj (hm.symm.trans b)
  exact ⟨v, p, q⟩
theorem BetaConv.app_congr {f f' a a'} (hf : BetaConv f f') (ha : BetaConv a a') :
    BetaConv (app f a) (app f' a') := by
  obtain ⟨fv, pf, qf⟩ := hf; obtain ⟨av, pa, qa⟩ := ha
  exact ⟨app fv av, steps_app pf pa, steps_app qf qa⟩
theorem BetaConv.lam_congr {b b'} (hb : BetaConv b b') : BetaConv (lam b) (lam b') := by
  obtain ⟨v, p, q⟩ := hb; exact ⟨lam v, p.context lam Beta.body, q.context lam Beta.body⟩
theorem BetaConv.lift_congr (d : Nat) {t u} (h : BetaConv t u) : BetaConv (lift d t) (lift d u) := by
  obtain ⟨v, p, q⟩ := h; exact ⟨lift d v, steps_lift_of p, steps_lift_of q⟩
theorem BetaConv.hasNormalForm_iff {t u} (h : BetaConv t u) : HasNormalForm t ↔ HasNormalForm u := by
  have dir : ∀ {x y}, BetaConv x y → HasNormalForm x → HasNormalForm y := by
    rintro x y ⟨v, px, py⟩ ⟨nf, s, hnf⟩
    obtain ⟨w, s1, s2⟩ := confluence px s
    cases s2 with | refl => exact ⟨nf, py.trans s1, hnf⟩ | next st _ => exact False.elim (hnf ⟨_, st⟩)
  exact ⟨dir h, dir h.symm⟩
abbrev Cls := Term → Prop
def ClosedCls (C : Cls) : Prop := ∀ t u, BetaConv t u → C t → C u
def ClsApp (A B C : Cls) : Prop := ∀ f x, A f → B x → C (app f x)
def ClsNorm (A : Cls) : Prop := ∀ t, A t → HasNormalForm t
def IsLamCls (A : Cls) : Prop := ∀ t, A t → ∃ b, BetaConv t (lam b)
def ClsN : Cls := fun t => ∃ n, 0 < n ∧ BetaConv t (num n)
def RigidNF (t : Term) : Prop := Normal t ∧ ∀ b, t ≠ lam b
def ClsR : Cls := fun t => ∃ u, RigidNF u ∧ BetaConv t u
def ClsConst (C : Cls) : Cls := fun t => ∃ b, C b ∧ BetaConv t (lam (lift 0 b))
def ClsP (A : Cls) : Cls := fun t => ∃ a k, 0 < k ∧ A a ∧ BetaConv t (lam (iter k (lift 0 a) (var 0)))
theorem closed_ClsN : ClosedCls ClsN := fun _ _ h ⟨n, hn, hc⟩ => ⟨n, hn, h.symm.trans hc⟩
theorem closed_ClsR : ClosedCls ClsR := fun _ _ h ⟨u, hr, hc⟩ => ⟨u, hr, h.symm.trans hc⟩
theorem closed_ClsConst (C : Cls) : ClosedCls (ClsConst C) := fun _ _ h ⟨b, hb, hc⟩ => ⟨b, hb, h.symm.trans hc⟩
theorem closed_ClsP (A : Cls) : ClosedCls (ClsP A) := fun _ _ h ⟨a, k, hk, ha, hc⟩ => ⟨a, k, hk, ha, h.symm.trans hc⟩
theorem cls_NN : ClsApp ClsN ClsN ClsN := by
  rintro f x ⟨a, ha, hf⟩ ⟨b, hb, hx⟩
  exact ⟨b ^ a, Nat.pow_pos hb, (hf.app_congr hx).trans (.of_steps (exp b a ha))⟩
theorem cls_NA (A : Cls) : ClsApp ClsN A (ClsP A) := by
  rintro f a ⟨k, hk, hf⟩ ha
  exact ⟨a, k, hk, ha, (hf.app_congr (.refl a)).trans (.of_steps (apply_num k a))⟩
theorem cls_NP (A : Cls) : ClsApp ClsN (ClsP A) (ClsP A) := by
  rintro f p ⟨m, hm, hf⟩ ⟨a, n, hn, ha, hp⟩
  refine ⟨a, n * m, Nat.mul_pos hn hm, ha, ?_⟩
  have h1 : BetaConv (app f p) (lam (iter m (lift 0 (lam (iter n (lift 0 a) (var 0)))) (var 0))) :=
    (hf.app_congr hp).trans (.of_steps (apply_num m _))
  have hstep : ∀ j, Steps (iter j (lam (iter n (lift 0 (lift 0 a)) (var 0))) (var 0))
      (iter (n * j) (lift 0 a) (var 0)) := fun j => by
    induction j with
    | zero => rw [Nat.mul_zero]; exact .refl
    | succ j ih =>
      rw [iter, Nat.mul_succ, iter_add]
      refine (ih.context (app _) Beta.right).trans (.next .root ?_)
      rw [subst_iter, sub_lift]; exact .refl
  have hl : lift 0 (lam (iter n (lift 0 a) (var 0))) = lam (iter n (lift 0 (lift 0 a)) (var 0)) := by
    simp only [lift, lift_iter, Nat.zero_lt_succ, ↓reduceIte]
    rw [(lift_lift a (Nat.zero_le 0)).symm]
  rw [hl] at h1
  exact h1.trans (.of_steps ((hstep m).context lam Beta.body))
theorem cls_Const {C : Cls} (X : Cls) (hC : ClosedCls C) : ClsApp (ClsConst C) X C := by
  rintro f x ⟨b, hb, hf⟩ _
  exact hC b (app f x) ((hf.app_congr (.refl x)).trans (.of_steps (.next .root (by rw [sub_lift]; exact .refl)))).symm hb
theorem cls_R {X : Cls} (hX : ClsNorm X) : ClsApp ClsR X ClsR := by
  rintro f x ⟨u, hu, hf⟩ hx
  obtain ⟨v, sv, hv⟩ := hX x hx
  exact ⟨app u v, ⟨neutral_app hu.1 hu.2 hv, fun _ eq => nomatch eq⟩, hf.app_congr (.of_steps sv)⟩
theorem cls_P_ind {A X Y : Cls} (hY : ClosedCls Y) (h1 : ClsApp A X Y) (h2 : ClsApp A Y Y) :
    ClsApp (ClsP A) X Y := by
  rintro f x ⟨a, k, hk, ha, hf⟩ hx
  have hred : BetaConv (app f x) (iter k a x) :=
    (hf.app_congr (.refl x)).trans (.of_steps (.next .root (by rw [subst_iter, sub_lift]; exact .refl)))
  have hiter : Y (iter k a x) := by
    clear hf hred
    cases k with
    | zero => omega
    | succ m =>
      clear hk
      induction m with | zero => exact h1 a x ha hx | succ _ ih => exact h2 a _ ha ih
  exact hY _ _ hred.symm hiter
theorem cls_lam_sub_P {L : Cls} (hL : IsLamCls L) : ∀ t, L t → ClsP L t := by
  intro t ht; obtain ⟨b, htb⟩ := hL t ht
  refine ⟨t, 1, Nat.zero_lt_one, ht, ?_⟩
  have h1 : BetaConv (lam (app (lift 0 t) (var 0))) (lam (app (lam (lift 1 b)) (var 0))) :=
    ((htb.lift_congr 0).app_congr (.refl (var 0))).lam_congr
  have h2 : Steps (lam (app (lam (lift 1 b)) (var 0))) (lam b) :=
    (Steps.next Beta.root (by rw [subst_zero_lift_one]; exact .refl)).context lam Beta.body
  exact htb.trans ((BetaConv.of_steps h2).symm.trans h1.symm)
theorem cls_norm_N : ClsNorm ClsN := fun _ ⟨n, _, hc⟩ => hc.hasNormalForm_iff.mpr ⟨num n, .refl, normal n⟩
theorem cls_norm_R : ClsNorm ClsR := fun _ ⟨u, hu, hc⟩ => hc.hasNormalForm_iff.mpr ⟨u, .refl, hu.1⟩
theorem cls_norm_Const {C : Cls} (hC : ClsNorm C) : ClsNorm (ClsConst C) := by
  rintro _ ⟨b, hb, hc⟩; obtain ⟨nf, s, hnf⟩ := hC b hb
  refine hc.hasNormalForm_iff.mpr ⟨lam (lift 0 nf), (steps_lift_of s).context lam Beta.body, ?_⟩
  rintro ⟨_, st⟩; cases st with | body st' => exact (normal_lift_iff 0 nf).1 hnf ⟨_, st'⟩
theorem cls_norm_lam {A : Cls} (hL : IsLamCls A)
    (hR : ∀ t, A t → HasNormalForm (app (lift 0 t) (var 0))) : ClsNorm A := by
  intro t ht; obtain ⟨b, htb⟩ := hL t ht
  have hconv : BetaConv (app (lift 0 t) (var 0)) b :=
    ((htb.lift_congr 0).app_congr (.refl (var 0))).trans
      (.of_steps (.next .root (by rw [subst_zero_lift_one]; exact .refl)))
  obtain ⟨nf, s, hnf⟩ := hconv.hasNormalForm_iff.mp (hR t ht)
  refine htb.hasNormalForm_iff.mpr ⟨lam nf, s.context lam Beta.body, ?_⟩
  rintro ⟨_, st⟩; cases st with | body st' => exact hnf ⟨_, st'⟩

-- ============================================================================
-- 5. BLC EvenBlock Line Verifier (`BE <pre|post> <bits> <k>`) and `#guard`s
-- ============================================================================

def countOnes : List Char → Nat → Option (Nat × List Char)
  | '1' :: cs, acc => countOnes cs (acc + 1)
  | '0' :: cs, acc => some (acc, cs)
  | _, _ => none
def parseBlcAux : Nat → List Char → Nat → Option (Term × List Char)
  | 0, _, _ => none
  | fuel + 1, '0' :: '0' :: cs, depth => do
    let (b, rest) ← parseBlcAux fuel cs (depth + 1); return (lam b, rest)
  | fuel + 1, '0' :: '1' :: cs, depth => do
    let (f, mid) ← parseBlcAux fuel cs depth
    let (a, rest) ← parseBlcAux fuel mid depth; return (app f a, rest)
  | _ + 1, '1' :: cs, depth => do
    let (idx, rest) ← countOnes cs 0; guard (idx < depth); return (var idx, rest)
  | _, _, _ => none
def parseBlc (bits : String) : Option Term := do
  let cs := bits.toList
  let (t, rest) ← parseBlcAux (cs.length + 1) cs 0
  guard rest.isEmpty; return t
def verifyEvenBlockTerm (t : Term) : List String → Bool
  | ["pre", ks] =>
    match ks.toNat? with
    | some k =>
      if 1 ≤ k then
        let f := Fpre (2 * k)
        decide (t = app delta f) || decide (t = app f f)
      else false
    | none => false
  | ["post", "1"] => decide (t = app delta Jpost) || decide (t = app Jpost Jpost)
  | _ => false
theorem verifyEvenBlockTerm_sound {t : Term} {spec : List String}
    (h : verifyEvenBlockTerm t spec = true) : HasNormalForm t := by
  cases spec with
  | nil => cases h
  | cons kind rest =>
    by_cases hpre : kind = "pre"
    · subst hpre
      cases rest with
      | nil => cases h
      | cons ks tl =>
        cases tl with
        | cons _ _ => simp [verifyEvenBlockTerm] at h
        | nil =>
          simp only [verifyEvenBlockTerm] at h
          cases hk : ks.toNat? with
          | none => simp [hk] at h
          | some k =>
            simp only [hk] at h
            split at h
            · simp only [Bool.or_eq_true, decide_eq_true_eq] at h
              rcases h with rfl | rfl
              · exact ⟨lam (Upre (2 * k) (Mpre (2 * k))),
                  delta_Fpre_normal (2 * k) (by omega) ⟨k, rfl⟩, normal_lam_Upre _ _⟩
              · exact ⟨lam (Upre (2 * k) (Mpre (2 * k))),
                  Fpre_self_normal (2 * k) (by omega) ⟨k, rfl⟩, normal_lam_Upre _ _⟩
            · cases h
    · by_cases hpost : kind = "post"
      · subst hpost
        cases rest with
        | nil => cases h
        | cons ks tl =>
          cases tl with
          | cons _ _ => simp [verifyEvenBlockTerm] at h
          | nil =>
            by_cases h1 : ks = "1"
            · subst h1
              simp only [verifyEvenBlockTerm, Bool.or_eq_true, decide_eq_true_eq] at h
              rcases h with rfl | rfl
              · exact ⟨num (2 ^ Ypost), delta_Jpost_normal, normal _⟩
              · exact ⟨num (2 ^ Ypost), Jpost_self_normal, normal _⟩
            · simp [verifyEvenBlockTerm, h1] at h
      · cases rest <;> simp [verifyEvenBlockTerm, hpre, hpost] at h
def splitBlcEvenBlockArgs : List String → Option (String × List String)
  | "BE" :: kind :: bits :: rest => some (bits, kind :: rest)
  | kind :: bits :: rest =>
    if kind == "pre" || kind == "post" then some (bits, kind :: rest) else none
  | _ => none
def verifyBlcEvenBlockLine (args : List String) : Bool :=
  match splitBlcEvenBlockArgs args with
  | some (bits, spec) =>
    match parseBlc bits with
    | some t => verifyEvenBlockTerm t spec
    | none => false
  | none => false
theorem verifyBlcEvenBlockLine_sound {args : List String}
    (h : verifyBlcEvenBlockLine args = true) :
    ∃ bits spec t, splitBlcEvenBlockArgs args = some (bits, spec) ∧
      parseBlc bits = some t ∧ HasNormalForm t := by
  unfold verifyBlcEvenBlockLine at h
  cases hs : splitBlcEvenBlockArgs args with
  | none => simp [hs] at h
  | some p =>
    rcases p with ⟨bits, spec⟩; simp only [hs] at h
    cases hp : parseBlc bits with
    | none => simp [hp] at h
    | some t => simp only [hp] at h; exact ⟨bits, spec, t, rfl, hp, verifyEvenBlockTerm_sound h⟩
#guard verifyBlcEvenBlockLine ["BE", "pre", "0100011010000110000101100000011100111010110", "1"] = true
#guard verifyBlcEvenBlockLine ["BE", "post", "0100011010000101100000011100111010000110110", "1"] = true
#guard verifyBlcEvenBlockLine ["BE", "pre", "010001101000011010", "1"] = false
#guard verifyBlcEvenBlockLine ["BE", "post", "010001101000011010", "1"] = false
#guard verifyBlcEvenBlockLine ["BE", "pre", "0100011010000110000101100000011100111010110", "0"] = false
#guard verifyBlcEvenBlockLine ["BE", "post", "0100011010000101100000011100111010000110110", "2"] = false

end Limb.Theory.DecoratedChurch
