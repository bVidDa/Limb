import Trap
import Confluence

/-!
Core shared lemmas for Limb's Chaitin's Omega (`Ω_λ`) Lean 4 verification:
1. `NeutralNormal`, `HasNeutralNF`, T1 (`subst_neutral_normal`), and public `Steps` congruences.
2. Syntactic `FreeIn` invariance under lifting, substitution, and β-reduction.
3. Standard combinators `combI`, `combK`, `combKI` and their multi-step reductions.
4. Exact `Nat` uniform contraction (`13/16` -> `postfix_le_mu`, `trunc430_le_mu`, zero Mathlib).
-/
namespace Limb.OmegaVerify
open Limb.Trap Limb.Trap.Term

/-! ### Part 1: `NeutralNormal`, T1 (`subst_neutral_normal`), and Public `Steps` Congruences -/

/-- Neutral normal form: variable head applied to zero or more normal arguments. -/
inductive NeutralNormal : Term → Prop where
  | var (i : Nat) : NeutralNormal (var i)
  | app : NeutralNormal f → Normal a → NeutralNormal (app f a)

def HasNeutralNF (t : Term) : Prop := ∃ v, Steps t v ∧ NeutralNormal v

theorem NeutralNormal.not_lam (h : NeutralNormal t) : ∀ b, t ≠ lam b := by
  cases h <;> intro b e <;> cases e

theorem NeutralNormal.normal (h : NeutralNormal t) : Normal t := by
  induction h with
  | var _ => rintro ⟨_, p⟩; cases p
  | app hf ha ih =>
    rintro ⟨_, p⟩
    cases p with
    | root => exact hf.not_lam _ rfl
    | left q => exact ih ⟨_, q⟩
    | right q => exact ha ⟨_, q⟩

theorem HasNeutralNF.hasNF (h : HasNeutralNF t) : HasNormalForm t :=
  let ⟨v, s, hv⟩ := h; ⟨v, s, hv.normal⟩

theorem normal_lam (h : Normal b) : Normal (lam b) := by
  rintro ⟨_, p⟩
  cases p with
  | body q => exact h ⟨_, q⟩

theorem normal_cases (h : Normal t) : NeutralNormal t ∨ ∃ b, t = lam b ∧ Normal b := by
  induction t with
  | var i => exact .inl (.var i)
  | lam b _ => exact .inr ⟨b, rfl, fun ⟨u, p⟩ => h ⟨lam u, .body p⟩⟩
  | app f a il _ =>
    have hf : Normal f := fun ⟨u, p⟩ => h ⟨app u a, .left p⟩
    have ha : Normal a := fun ⟨u, p⟩ => h ⟨app f u, .right p⟩
    rcases il hf with nf | ⟨b, eq, _⟩
    · exact .inl (.app nf ha)
    · rw [eq] at h; exact False.elim (h ⟨_, .root⟩)

theorem lift_normal_both (k : Nat) (t : Term) :
    (NeutralNormal t → NeutralNormal (lift k t)) ∧ (Normal t → Normal (lift k t)) := by
  induction t generalizing k with
  | var i => exact ⟨fun _ => .var _, fun _ => (NeutralNormal.var _).normal⟩
  | lam b ih =>
    refine ⟨fun h => False.elim (h.not_lam b rfl), fun h => ?_⟩
    have hb : Normal b := fun ⟨u, p⟩ => h ⟨lam u, .body p⟩
    exact normal_lam ((ih (k + 1)).2 hb)
  | app f a il ir =>
    refine ⟨fun h => ?_, fun h => ?_⟩
    · cases h with | app hf ha => exact .app ((il k).1 hf) ((ir k).2 ha)
    · rcases normal_cases h with nf | ⟨_, eq, _⟩
      · cases nf with | app hf ha => exact (NeutralNormal.app ((il k).1 hf) ((ir k).2 ha)).normal
      · cases eq

/-- Theorem T1: Substituting a neutral normal term preserves both `NeutralNormal` and `Normal`. -/
theorem subst_neutral_normal {k : Nat} {u t : Term} (hu : NeutralNormal u) :
    (NeutralNormal t → NeutralNormal (subst k u t)) ∧
    (Normal t → Normal (subst k u t)) := by
  induction t generalizing k u with
  | var i =>
    have hn : NeutralNormal (subst k u (var i)) := by
      simp only [subst]
      split
      · exact .var i
      · split
        · exact hu
        · exact .var (i - 1)
    exact ⟨fun _ => hn, fun _ => hn.normal⟩
  | lam b ih =>
    refine ⟨fun h => False.elim (h.not_lam b rfl), fun h => ?_⟩
    have hb : Normal b := fun ⟨w, p⟩ => h ⟨lam w, .body p⟩
    exact normal_lam ((ih ((lift_normal_both 0 u).1 hu)).2 hb)
  | app f a il ir =>
    refine ⟨fun h => ?_, fun h => ?_⟩
    · cases h with | app hf ha => exact .app ((il hu).1 hf) ((ir hu).2 ha)
    · rcases normal_cases h with nf | ⟨_, eq, _⟩
      · cases nf with | app hf ha => exact (NeutralNormal.app ((il hu).1 hf) ((ir hu).2 ha)).normal
      · cases eq

theorem steps_lam (p : Steps b b') : Steps (lam b) (lam b') :=
  p.context lam Beta.body

theorem steps_app (pf : Steps f f') (pa : Steps a a') : Steps (app f a) (app f' a') :=
  (pf.context (fun x => app x a) Beta.left).trans (pa.context (app f') Beta.right)

theorem steps_lift (p : Steps t t') (k : Nat) : Steps (lift k t) (lift k t') := by
  induction p with
  | refl => exact .refl
  | next s _ ih => exact (s.par.weaken k).steps.trans ih

theorem steps_subst_left (p : Steps t t') (u : Term) (k : Nat) :
    Steps (subst k u t) (subst k u t') := by
  induction p with
  | refl => exact .refl
  | next s _ ih => exact (s.par.sub (Par.refl u) k).steps.trans ih

theorem steps_subst_right (p : Steps u u') (t : Term) (k : Nat) :
    Steps (subst k u t) (subst k u' t) := by
  induction p with
  | refl => exact .refl
  | next s _ ih => exact ((Par.refl t).sub s.par k).steps.trans ih

theorem steps_subst_both (pt : Steps t t') (pu : Steps u u') (k : Nat) :
    Steps (subst k u t) (subst k u' t') :=
  (steps_subst_left pt u k).trans (steps_subst_right pu t' k)

theorem app_neutral_normal (hf : HasNeutralNF f) (ha : HasNormalForm a) :
    HasNeutralNF (app f a) := by
  obtain ⟨f', sf, nf⟩ := hf
  obtain ⟨a', sa, na⟩ := ha
  exact ⟨app f' a', steps_app sf sa, .app nf na⟩

theorem app_normal_neutral (hf : HasNormalForm f) (ha : HasNeutralNF a) :
    HasNormalForm (app f a) := by
  obtain ⟨f', sf, nf⟩ := hf
  obtain ⟨a', sa, na⟩ := ha
  rcases normal_cases nf with hnf | ⟨b, eq, nb⟩
  · exact ⟨app f' a', steps_app sf sa, (NeutralNormal.app hnf na.normal).normal⟩
  · subst eq
    exact ⟨subst 0 a' b, (steps_app sf sa).trans (.next .root .refl),
      (subst_neutral_normal na).2 nb⟩

theorem app_lam_neutral (hb : HasNeutralNF b) (ha : HasNeutralNF a) :
    HasNeutralNF (app (lam b) a) := by
  obtain ⟨b', sb, nb⟩ := hb
  obtain ⟨a', sa, na⟩ := ha
  exact ⟨subst 0 a' b', .next .root (steps_subst_both sb sa 0), (subst_neutral_normal na).1 nb⟩

theorem app_lam_normal_neutral (hb : HasNormalForm b) (ha : HasNeutralNF a) :
    HasNormalForm (app (lam b) a) := by
  obtain ⟨b', sb, nb⟩ := hb
  obtain ⟨a', sa, na⟩ := ha
  exact ⟨subst 0 a' b', .next .root (steps_subst_both sb sa 0), (subst_neutral_normal na).2 nb⟩

/-! ### Part 2: Syntactic `FreeIn` Invariance & Combinators -/

/-- Syntactic free occurrence of De Bruijn index `k`. -/
def FreeIn (k : Nat) : Term → Prop
  | var i => i = k
  | lam b => FreeIn (k + 1) b
  | app f a => FreeIn k f ∨ FreeIn k a

theorem subst_not_free {k : Nat} {t : Term} (h : ¬ FreeIn k t) (u v : Term) :
    subst k u t = subst k v t := by
  induction t generalizing k u v with
  | var i =>
    have ne : i ≠ k := h
    simp [subst, ne]
  | lam b ih => exact congrArg lam (ih h (lift 0 u) (lift 0 v))
  | app f a il ir =>
    exact app_eq (il (fun p => h (.inl p)) u v) (ir (fun p => h (.inr p)) u v)

theorem not_free_lift_hi {k j : Nat} {t : Term} (h : k < j) (hf : ¬ FreeIn k t) :
    ¬ FreeIn k (lift j t) := by
  induction t generalizing k j with
  | var i =>
    simp only [lift, FreeIn] at hf ⊢
    split
    · exact hf
    · omega
  | lam b ih => exact ih (Nat.succ_lt_succ h) hf
  | app f a il ir =>
    rintro (p | p)
    · exact il h (fun q => hf (.inl q)) p
    · exact ir h (fun q => hf (.inr q)) p

theorem freeIn_lift_inv {k j : Nat} {t : Term} (h : FreeIn (bump j k) (lift j t)) :
    FreeIn k t := by
  induction t generalizing k j with
  | var i =>
    simp only [lift, FreeIn, bump] at h ⊢
    split at h <;> split at h <;> omega
  | lam b ih =>
    have e : bump (j + 1) (k + 1) = bump j k + 1 := bump_succ j k
    rw [lift, FreeIn, ← e] at h
    exact ih h
  | app f a il ir =>
    rcases h with p | p
    · exact .inl (il p)
    · exact .inr (ir p)

theorem freeIn_subst {k j : Nat} {u t : Term} (h : FreeIn j (subst k u t)) :
    FreeIn (bump k j) t ∨ FreeIn j u := by
  induction t generalizing k j u with
  | var i =>
    simp only [subst] at h
    split at h
    · simp only [FreeIn] at h; left; simp only [FreeIn, bump]; split <;> omega
    · split at h
      · exact .inr h
      · simp only [FreeIn] at h; left; simp only [FreeIn, bump]; split <;> omega
  | lam b ih =>
    rcases ih h with hb | hu
    · left; rw [FreeIn, ← bump_succ]; exact hb
    · right; exact freeIn_lift_inv (j := 0) (by simpa [bump] using hu)
  | app f a il ir =>
    rcases h with p | p
    · rcases il p with q | q; exact .inl (.inl q); exact .inr q
    · rcases ir p with q | q; exact .inl (.inr q); exact .inr q

theorem beta_freeIn {k : Nat} (s : Beta t u) (h : FreeIn k u) : FreeIn k t := by
  induction s generalizing k with
  | root =>
    rcases freeIn_subst h with hb | ha
    · exact .inl (by simpa [FreeIn, bump] using hb)
    · exact .inr ha
  | body _ ih => exact ih h
  | left _ ih => rcases h with p | p; exact .inl (ih p); exact .inr p
  | right _ ih => rcases h with p | p; exact .inl p; exact .inr (ih p)

theorem steps_freeIn {k : Nat} (s : Steps t u) (h : FreeIn k u) : FreeIn k t := by
  induction s with
  | refl => exact h
  | next b _ ih => exact beta_freeIn b (ih h)

def combI : Term := lam (var 0)
def combK : Term := lam (lam (var 1))
def combKI : Term := lam (lam (var 0))

theorem step_k (x y : Term) : Steps (app (app combK x) y) x := by
  have s1 : Beta (app combK x) (lam (lift 0 x)) := .root
  have s2 : Steps (app (app combK x) y) (app (lam (lift 0 x)) y) := .next (.left s1) .refl
  have s3 : Beta (app (lam (lift 0 x)) y) (subst 0 y (lift 0 x)) := .root
  rw [sub_lift] at s3
  exact s2.trans (.next s3 .refl)

theorem step_ki (y x : Term) : Steps (app (app combKI y) x) x := by
  have s1 : Beta (app combKI y) combI := .root
  have s2 : Steps (app (app combKI y) x) (app combI x) := .next (.left s1) .refl
  have s3 : Beta (app combI x) x := .root
  exact s2.trans (.next s3 .refl)

/-! ### Part 3: Exact `Nat` Uniform Contraction (`13/16` -> `postfix_le_mu`) -/

def q128 : Nat := 2 ^ 128

/-- Pure `Nat` uniform contraction arithmetic: `(13/16)^430 < 2^{-128}` (zero Mathlib / Real). -/
theorem contraction_13_16 :
    (13 ^ 215 * 13 ^ 215) * q128 < (16 ^ 215 * 16 ^ 215) := by decide

def iterNat (f : Nat → Nat) : Nat → Nat → Nat
  | 0, x => x
  | n + 1, x => iterNat f n (f x)

theorem iterNat_mono {f : Nat → Nat} (hm : ∀ a b, a ≤ b → f a ≤ f b)
    (n : Nat) {a b : Nat} (h : a ≤ b) : iterNat f n a ≤ iterNat f n b := by
  induction n generalizing a b with
  | zero => exact h
  | succ n ih => exact ih (hm a b h)

private theorem iterNat_succ_right (f : Nat → Nat) (n x : Nat) :
    iterNat f (n + 1) x = f (iterNat f n x) := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => exact ih (f x)

theorem iterNat_postfix {f : Nat → Nat} (hm : ∀ a b, a ≤ b → f a ≤ f b)
    {y : Nat} (hy : y ≤ f y) (n : Nat) : y ≤ iterNat f n y := by
  induction n with
  | zero => exact Nat.le_refl y
  | succ n ih =>
    rw [iterNat_succ_right]
    exact Nat.le_trans hy (hm _ _ ih)

theorem iterNat_fix {f : Nat → Nat} {mu : Nat} (hmu : f mu = mu) (n : Nat) :
    iterNat f n mu = mu := by
  induction n with
  | zero => rfl
  | succ n ih => rw [iterNat, hmu, ih]

theorem iterNat_contract {f : Nat → Nat}
    (hc : ∀ a b, 16 * (f a - f b) ≤ 13 * (a - b)) (n a b : Nat) :
    16 ^ n * (iterNat f n a - iterNat f n b) ≤ 13 ^ n * (a - b) := by
  induction n generalizing a b with
  | zero => simp [iterNat]
  | succ n ih =>
    have hstep := ih (f a) (f b)
    have h1 := hc a b
    calc 16 ^ (n + 1) * (iterNat f n (f a) - iterNat f n (f b))
        = 16 * (16 ^ n * (iterNat f n (f a) - iterNat f n (f b))) := by
            rw [Nat.pow_succ, Nat.mul_comm (16 ^ n) 16, Nat.mul_assoc]
      _ ≤ 16 * (13 ^ n * (f a - f b)) := Nat.mul_le_mul_left 16 hstep
      _ = 13 ^ n * (16 * (f a - f b)) := by rw [Nat.mul_left_comm]
      _ ≤ 13 ^ n * (13 * (a - b)) := Nat.mul_le_mul_left (13 ^ n) h1
      _ = 13 ^ (n + 1) * (a - b) := by rw [Nat.pow_succ, Nat.mul_assoc]

private theorem iterNat_add (f : Nat → Nat) (m n x : Nat) :
    iterNat f (m + n) x = iterNat f n (iterNat f m x) := by
  induction m generalizing x with
  | zero => simp [iterNat]
  | succ m ih => rw [Nat.succ_add, iterNat, iterNat, ih]

/-- Uniform contraction post-fixpoint theorem: any one-step post-fixpoint `y ≤ F_q128 y ≤ F y`
    under a `(13, 16)`-contractive monotone operator `F` satisfies `y ≤ mu` (exact, zero ULP drift). -/
theorem postfix_le_mu {f fQ : Nat → Nat} {y mu : Nat}
    (hm : ∀ a b, a ≤ b → f a ≤ f b)
    (hc : ∀ a b, 16 * (f a - f b) ≤ 13 * (a - b))
    (hfloor : ∀ x, fQ x ≤ f x)
    (hpost : y ≤ fQ y) (hmu : f mu = mu) (hcap : y ≤ q128) :
    y ≤ mu := by
  have hy : y ≤ f y := Nat.le_trans hpost (hfloor y)
  have h430 : y ≤ iterNat f (215 + 215) y := iterNat_postfix hm hy (215 + 215)
  have h430' : y ≤ iterNat f 215 (iterNat f 215 y) := by rwa [iterNat_add] at h430
  have hsub : y - mu ≤ iterNat f 215 (iterNat f 215 y) - iterNat f 215 (iterNat f 215 mu) := by
    rw [iterNat_fix hmu 215, iterNat_fix hmu 215]
    exact Nat.sub_le_sub_right h430' mu
  have hc1 := iterNat_contract hc 215 (iterNat f 215 y) (iterNat f 215 mu)
  have hc2 := iterNat_contract hc 215 y mu
  let p13 := 13 ^ 215
  let p16 := 16 ^ 215
  have hbound : (p16 * p16) * (y - mu) < p16 * p16 := by
    calc (p16 * p16) * (y - mu)
        ≤ (p16 * p16) * (iterNat f 215 (iterNat f 215 y) - iterNat f 215 (iterNat f 215 mu)) :=
          Nat.mul_le_mul_left _ hsub
      _ = p16 * (p16 * (iterNat f 215 (iterNat f 215 y) - iterNat f 215 (iterNat f 215 mu))) :=
          Nat.mul_assoc _ _ _
      _ ≤ p16 * (p13 * (iterNat f 215 y - iterNat f 215 mu)) := Nat.mul_le_mul_left p16 hc1
      _ = p13 * (p16 * (iterNat f 215 y - iterNat f 215 mu)) := Nat.mul_left_comm _ _ _
      _ ≤ p13 * (p13 * (y - mu)) := Nat.mul_le_mul_left p13 hc2
      _ = (p13 * p13) * (y - mu) := (Nat.mul_assoc _ _ _).symm
      _ ≤ (p13 * p13) * q128 := Nat.mul_le_mul_left _ (Nat.le_trans (Nat.sub_le y mu) hcap)
      _ < p16 * p16 := contraction_13_16
  rcases Nat.eq_zero_or_pos (y - mu) with hz | hpos
  · exact Nat.le_of_sub_eq_zero hz
  · have hmul : p16 * p16 ≤ (p16 * p16) * (y - mu) := by
      have h1 := Nat.mul_le_mul_left (p16 * p16) hpos
      rw [Nat.mul_one] at h1
      exact h1
    exact False.elim (Nat.not_le_of_gt hbound hmul)

/-- Finite truncation bound: `iterNat f 430 0 ≤ mu` for any monotone fixpoint `f mu = mu`. -/
theorem trunc430_le_mu {f : Nat → Nat} {mu : Nat}
    (hm : ∀ a b, a ≤ b → f a ≤ f b) (hmu : f mu = mu) :
    iterNat f 430 0 ≤ mu := by
  rw [← iterNat_fix hmu 430]
  exact iterNat_mono hm 430 (Nat.zero_le mu)

end Limb.OmegaVerify
