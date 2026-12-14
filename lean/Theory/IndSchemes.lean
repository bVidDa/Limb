import Theory.Schemes

/-!
Inductive parametric divergence schemes (`IH` head descent and `IR` structural recurrence)
over iterated single-hole contexts `iterCtx c n x` and affine iteration counts `a * n + b`.

Supports:
- Symbolic template evaluation `Tmpl.eval` under arbitrary environments `EnvT`.
- Verified macro-lemmas proved by `Nat.rec` (`proveInd`: quadratic, cubic, double,
  coupled-affine) and `Nat.strongRecOn` (`proveInd2`: Fibonacci / 2-step recurrences).
- Symbolic proof operations `b`, `h`, `u`, `f`, `z`, `s`, `m`, `c`.
- Mode `IH`: head descent via `Nat.strongRecOn` on `Limb.Height.Stops` (`NoWHNF`).
- Mode `IR`: structural recurrence via `Limb.Recurrence.endless`.
- `verifyIndTerm` (reusable directly by `BlcVerify.lean` for tag `BInd`), `checkLine`, `audit`.
-/
namespace Limb.Theory.IndSchemes
open Limb.Trap Limb.Trap.Term Limb.Verify Limb.Theory.Schemes

-- Local term environment & lifting/substitution lemmas
abbrev EnvT := Nat → Term
def pushT (ρ : EnvT) (t : Term) : EnvT | 0 => t | i + 1 => ρ i
def up (ρ : EnvT) : EnvT := pushT (fun i => lift 0 (ρ i)) (var 0)
def idEnv : EnvT := fun i => var i

theorem up_idEnv : up idEnv = idEnv := by
  funext i; cases i with | zero => rfl | succ j => simp [up, pushT, idEnv, lift]

theorem lift_stable {d j : Nat} {t : Term} (h : inScope d t = true) (le : d ≤ j) : lift j t = t := by
  induction t generalizing d j with
  | var i => have lt : i < d := of_decide_eq_true h; simp [lift, Nat.lt_of_lt_of_le lt le]
  | lam _ ih => exact congrArg Term.lam (ih (d := d + 1) h (Nat.succ_le_succ le))
  | app _ _ il ir => obtain ⟨hl, hr⟩ := Bool.and_eq_true_iff.mp h; exact app_eq (il hl le) (ir hr le)

-- Iterated contexts, affine counts, and templates
def iterCtx (c : Term) : Nat → Term → Term
  | 0, x => x
  | k + 1, x => subst 0 (iterCtx c k x) c

theorem iterCtx_add (c : Term) (m n : Nat) (x : Term) :
    iterCtx c (m + n) x = iterCtx c m (iterCtx c n x) := by
  induction m with | zero => simp [iterCtx] | succ m ih => rw [Nat.succ_add, iterCtx, iterCtx, ih]

theorem iterCtx_lift {c : Term} (hc : inScope 1 c = true) (k d : Nat) (x : Term) :
    lift d (iterCtx c k x) = iterCtx c k (lift d x) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [iterCtx, iterCtx, lift_sub_hi _ _ (Nat.zero_le d), lift_stable hc (Nat.succ_le_succ (Nat.zero_le d)), ih]

theorem iterCtx_subst {c : Term} (hc : inScope 1 c = true) (k d : Nat) (w x : Term) :
    subst d w (iterCtx c k x) = iterCtx c k (subst d w x) := by
  induction k with | zero => rfl | succ k ih => rw [iterCtx, iterCtx, composeSub hc, ih]

structure Lin where
  a : Nat
  b : Nat
  deriving DecidableEq

def Lin.eval (l : Lin) (n : Nat) : Nat := l.a * n + l.b
def Lin.comp (l k : Lin) : Lin := ⟨l.a * k.a, l.a * k.b + l.b⟩

theorem Lin.comp_eval (l k : Lin) (n : Nat) : (l.comp k).eval n = l.eval (k.eval n) := by
  simp only [Lin.comp, Lin.eval]; rw [Nat.mul_add, Nat.mul_assoc, Nat.add_assoc]

inductive Tmpl where
  | var (i : Nat)
  | lam (body : Tmpl)
  | app (f a : Tmpl)
  | rep (c : Term) (lin : Lin) (base : Tmpl)
  deriving DecidableEq

def Tmpl.repValid : Tmpl → Bool
  | .var _ => true | .lam b => b.repValid | .app f a => f.repValid && a.repValid
  | .rep c _ base => inScope 1 c && base.repValid

def Tmpl.valid (d : Nat) : Tmpl → Bool
  | .var i => decide (i < d) | .lam b => b.valid (d + 1)
  | .app f a => f.valid d && a.valid d | .rep c _ base => inScope 1 c && base.valid d

theorem Tmpl.valid_repValid {d : Nat} {t : Tmpl} (h : t.valid d = true) : t.repValid = true := by
  induction t generalizing d with
  | var _ => rfl | lam _ ih => exact ih h
  | app _ _ il ir => obtain ⟨hl, hr⟩ := Bool.and_eq_true_iff.mp h; exact Bool.and_eq_true_iff.mpr ⟨il hl, ir hr⟩
  | rep _ _ _ ih => obtain ⟨hc, hb⟩ := Bool.and_eq_true_iff.mp h; exact Bool.and_eq_true_iff.mpr ⟨hc, ih hb⟩

def Tmpl.eval (ρ : EnvT) (n : Nat) : Tmpl → Term
  | .var i => ρ i
  | .lam b => Term.lam (b.eval (up ρ) n)
  | .app f a => Term.app (f.eval ρ n) (a.eval ρ n)
  | .rep c lin base => iterCtx c (lin.eval n) (base.eval ρ n)

def enterTmpl : Term → Tmpl
  | .var i => .var i | .lam b => .lam (enterTmpl b) | .app f a => .app (enterTmpl f) (enterTmpl a)

theorem enterTmpl_repValid (t : Term) : (enterTmpl t).repValid = true := by
  induction t with
  | var _ => rfl | lam _ ih => exact ih
  | app _ _ il ir => simp [enterTmpl, Tmpl.repValid, il, ir]

theorem eval_congr {d : Nat} {t : Tmpl} (hv : t.valid d = true) {ρ σ : EnvT} {n : Nat}
    (h : ∀ i, i < d → ρ i = σ i) : t.eval ρ n = t.eval σ n := by
  induction t generalizing d ρ σ with
  | var i => exact h i (of_decide_eq_true hv)
  | lam _ ih =>
    apply congrArg Term.lam; apply ih hv; intro i hi
    cases i with | zero => rfl | succ j => exact congrArg (lift 0) (h j (Nat.lt_of_succ_lt_succ hi))
  | app _ _ il ir => obtain ⟨hl, hr⟩ := Bool.and_eq_true_iff.mp hv; exact app_eq (il hl h) (ir hr h)
  | rep _ _ _ ih => obtain ⟨_, hb⟩ := Bool.and_eq_true_iff.mp hv; exact congrArg _ (ih hb h)

def liftN : Nat → Term → Term | 0, u => u | k + 1, u => lift 0 (liftN k u)

theorem enterTmpl_eval_aux (d : Nat) (t : Term) (σ : EnvT) (x : Term) (n : Nat)
    (ht : inScope (d + 1) t = true) (hlo : ∀ i, i < d → σ i = var i) (hhi : σ d = liftN d x) :
    (enterTmpl t).eval σ n = subst d (liftN d x) t := by
  induction t generalizing d σ with
  | var i =>
    have hi : i < d + 1 := of_decide_eq_true ht; simp only [enterTmpl, Tmpl.eval, subst]
    by_cases hlt : i < d
    · simp only [hlt, ↓reduceIte]; exact hlo i hlt
    · have heq : i = d := by omega
      subst heq; simp only [Nat.lt_irrefl, ↓reduceIte]; exact hhi
  | lam _ ih =>
    simp only [enterTmpl, Tmpl.eval, subst]; apply congrArg Term.lam; apply ih (d + 1) (up σ) ht
    · intro i hi; cases i with
      | zero => rfl
      | succ j => simp only [up, pushT, hlo j (Nat.lt_of_succ_lt_succ hi), lift, Nat.not_lt_zero, ↓reduceIte]
    · simp only [up, pushT, hhi]; rfl
  | app _ _ il ir => obtain ⟨hf, ha⟩ := Bool.and_eq_true_iff.mp ht; exact app_eq (il d σ hf hlo hhi) (ir d σ ha hlo hhi)

theorem enterTmpl_eval_push {c : Term} (hc : inScope 1 c = true) (ρ : EnvT) (x : Term) (n : Nat) :
    (enterTmpl c).eval (pushT ρ x) n = subst 0 x c :=
  enterTmpl_eval_aux 0 c (pushT ρ x) x n hc (fun _ h => by omega) rfl

-- Lifting, substitution, instantiation, and affine parameter substitution
def liftTmpl (cut : Nat) : Tmpl → Tmpl
  | .var i => .var (if i < cut then i else i + 1)
  | .lam b => .lam (liftTmpl (cut + 1) b)
  | .app f a => .app (liftTmpl cut f) (liftTmpl cut a)
  | .rep c lin base => .rep c lin (liftTmpl cut base)

theorem liftTmpl_repValid {t : Tmpl} (hv : t.repValid = true) (cut : Nat) :
    (liftTmpl cut t).repValid = true := by
  induction t generalizing cut with
  | var _ => rfl | lam _ ih => exact ih hv _
  | app _ _ il ir => obtain ⟨hl, hr⟩ := Bool.and_eq_true_iff.mp hv; exact Bool.and_eq_true_iff.mpr ⟨il hl _, ir hr _⟩
  | rep _ _ _ ih => obtain ⟨hc, hb⟩ := Bool.and_eq_true_iff.mp hv; exact Bool.and_eq_true_iff.mpr ⟨hc, ih hb _⟩

theorem eval_lift_env {t : Tmpl} (hv : t.repValid = true) (k : Nat) (ρ : EnvT) (n : Nat) :
    lift k (t.eval ρ n) = t.eval (fun i => lift k (ρ i)) n := by
  induction t generalizing k ρ with
  | var _ => rfl
  | lam _ ih =>
    simp only [Tmpl.eval, lift]; apply congrArg Term.lam; rw [ih hv (k + 1) (up ρ)]
    congr 1; funext i; cases i with | zero => rfl | succ j => simp [up, pushT, lift_lift _ (Nat.zero_le k)]
  | app _ _ il ir => obtain ⟨hl, hr⟩ := Bool.and_eq_true_iff.mp hv; exact app_eq (il hl k ρ) (ir hr k ρ)
  | rep _ _ _ ih => obtain ⟨hc, hb⟩ := Bool.and_eq_true_iff.mp hv; simp only [Tmpl.eval, iterCtx_lift hc, ih hb k ρ]

theorem eval_liftTmpl (t : Tmpl) (cut : Nat) (ρ σ : EnvT) (n : Nat)
    (h : ∀ i, ρ (if i < cut then i else i + 1) = σ i) :
    (liftTmpl cut t).eval ρ n = t.eval σ n := by
  induction t generalizing cut ρ σ with
  | var i => exact h i
  | lam _ ih =>
    apply congrArg Term.lam; apply ih (cut + 1) (up ρ) (up σ); intro i
    cases i with
    | zero => simp [up, pushT]
    | succ j =>
      simp only [up, pushT]
      by_cases hj : j < cut
      · simp only [Nat.succ_lt_succ hj, ↓reduceIte]
        have := h j; simp only [hj, ↓reduceIte] at this; exact congrArg (lift 0) this
      · have hns : ¬ (j + 1 < cut + 1) := fun e => hj (Nat.lt_of_succ_lt_succ e)
        simp only [hns, ↓reduceIte]
        have := h j; simp only [hj, ↓reduceIte] at this; exact congrArg (lift 0) this
  | app _ _ il ir => exact app_eq (il cut ρ σ h) (ir cut ρ σ h)
  | rep _ _ _ ih => exact congrArg _ (ih cut ρ σ h)

theorem eval_liftTmpl_zero {t : Tmpl} (hv : t.repValid = true) (ρ : EnvT) (n : Nat) :
    (liftTmpl 0 t).eval (up ρ) n = lift 0 (t.eval ρ n) := by
  rw [eval_lift_env hv 0 ρ n]; apply eval_liftTmpl; intro i; simp [up, pushT]

def substTmpl (k : Nat) (u : Tmpl) : Tmpl → Tmpl
  | .var i => if i < k then .var i else if i = k then u else .var (i - 1)
  | .lam b => .lam (substTmpl (k + 1) (liftTmpl 0 u) b)
  | .app f a => .app (substTmpl k u f) (substTmpl k u a)
  | .rep c lin base => .rep c lin (substTmpl k u base)

theorem substTmpl_repValid {t u : Tmpl} (ht : t.repValid = true) (hu : u.repValid = true)
    (k : Nat) : (substTmpl k u t).repValid = true := by
  induction t generalizing k u with
  | var i =>
    simp only [substTmpl]
    by_cases h1 : i < k
    · simp [h1, Tmpl.repValid]
    · by_cases h2 : i = k <;> simp [h1, h2, hu, Tmpl.repValid]
  | lam _ ih => exact ih ht (liftTmpl_repValid hu 0) _
  | app _ _ il ir => obtain ⟨hl, hr⟩ := Bool.and_eq_true_iff.mp ht; exact Bool.and_eq_true_iff.mpr ⟨il hl hu k, ir hr hu k⟩
  | rep _ _ _ ih => obtain ⟨hc, hb⟩ := Bool.and_eq_true_iff.mp ht; exact Bool.and_eq_true_iff.mpr ⟨hc, ih hb hu k⟩

theorem eval_subst_env {t : Tmpl} (hv : t.repValid = true) {k : Nat} {w : Term} {ρ σ : EnvT}
    {n : Nat} (h : ∀ i, subst k w (ρ i) = σ i) : subst k w (t.eval ρ n) = t.eval σ n := by
  induction t generalizing k w ρ σ with
  | var i => exact h i
  | lam _ ih =>
    apply congrArg Term.lam; apply ih hv (k := k + 1) (w := lift 0 w); intro i
    cases i with
    | zero => simp [up, pushT, subst]
    | succ j => simp only [up, pushT]; rw [← lift_sub_lo _ _ (Nat.zero_le k), h j]
  | app _ _ il ir => obtain ⟨hl, hr⟩ := Bool.and_eq_true_iff.mp hv; exact app_eq (il hl h) (ir hr h)
  | rep _ _ _ ih => obtain ⟨hc, hb⟩ := Bool.and_eq_true_iff.mp hv; simp only [Tmpl.eval, iterCtx_subst hc, ih hb h]

theorem eval_substTmpl {t u : Tmpl} (hu : u.repValid = true) (k : Nat) (ρ : EnvT) (n : Nat) :
    (substTmpl k u t).eval ρ n =
      t.eval (fun i => if i < k then ρ i else if i = k then u.eval ρ n else ρ (i - 1)) n := by
  induction t generalizing k u ρ with
  | var i =>
    by_cases hlt : i < k
    · simp [substTmpl, Tmpl.eval, hlt]
    · by_cases heq : i = k <;> simp [substTmpl, Tmpl.eval, hlt, heq]
  | lam _ ih =>
    apply congrArg Term.lam; rw [ih (liftTmpl_repValid hu 0) (k + 1) (up ρ)]
    congr 1; funext i
    cases i with
    | zero => simp [up, pushT]
    | succ j =>
      by_cases hlt : j < k
      · simp only [up, pushT, Nat.succ_lt_succ hlt, hlt, ↓reduceIte]
      · have hns : ¬ (j + 1 < k + 1) := fun e => hlt (Nat.lt_of_succ_lt_succ e)
        by_cases heq : j = k
        · subst heq; simp only [hns, up, pushT, Nat.lt_irrefl, ↓reduceIte]; exact eval_liftTmpl_zero hu ρ n
        · have hne : j + 1 ≠ k + 1 := fun e => heq (Nat.succ.inj e)
          simp only [hns, hne, hlt, heq, ↓reduceIte, Nat.add_sub_cancel, up, pushT]
          cases j with | zero => omega | succ _ => rfl
  | app _ _ il ir => exact app_eq (il hu k ρ) (ir hu k ρ)
  | rep _ _ _ ih => exact congrArg _ (ih hu k ρ)

theorem eval_betaTmpl {b a : Tmpl} (hb : b.repValid = true) (ha : a.repValid = true)
    (ρ : EnvT) (n : Nat) : subst 0 (a.eval ρ n) (b.eval (up ρ) n) = (substTmpl 0 a b).eval ρ n := by
  rw [eval_substTmpl ha 0 ρ n]; apply eval_subst_env hb
  intro i; cases i with | zero => simp [up, pushT, subst] | succ j => simp [up, pushT, sub_lift]

theorem eval_substTmpl_enter {c : Term} (hc : inScope 1 c = true) {u : Tmpl}
    (hu : u.repValid = true) (ρ : EnvT) (n : Nat) :
    (substTmpl 0 u (enterTmpl c)).eval ρ n = subst 0 (u.eval ρ n) c := by
  rw [eval_substTmpl hu 0 ρ n]
  have hp : (fun i => if i < 0 then ρ i else if i = 0 then u.eval ρ n else ρ (i - 1)) =
      pushT ρ (u.eval ρ n) := by funext i; cases i <;> rfl
  rw [hp, enterTmpl_eval_push hc]

def Tmpl.substN (k : Lin) : Tmpl → Tmpl
  | .var i => .var i | .lam b => .lam (b.substN k)
  | .app f a => .app (f.substN k) (a.substN k) | .rep c lin base => .rep c (lin.comp k) (base.substN k)

theorem Tmpl.substN_valid {d : Nat} {t : Tmpl} (h : t.valid d = true) (k : Lin) :
    (t.substN k).valid d = true := by
  induction t generalizing d with
  | var _ => exact h | lam _ ih => exact ih h
  | app _ _ il ir => obtain ⟨hl, hr⟩ := Bool.and_eq_true_iff.mp h; exact Bool.and_eq_true_iff.mpr ⟨il hl, ir hr⟩
  | rep _ _ _ ih => obtain ⟨hc, hb⟩ := Bool.and_eq_true_iff.mp h; exact Bool.and_eq_true_iff.mpr ⟨hc, ih hb⟩

theorem Tmpl.eval_substN (t : Tmpl) (ρ : EnvT) (k : Lin) (n : Nat) :
    (t.substN k).eval ρ n = t.eval ρ (k.eval n) := by
  induction t generalizing ρ with
  | var _ => rfl | lam _ ih => exact congrArg Term.lam (ih (up ρ))
  | app _ _ il ir => exact app_eq (il ρ) (ir ρ)
  | rep _ _ _ ih => simp only [Tmpl.substN, Tmpl.eval, Lin.comp_eval, ih ρ]

def liftEnvTmpl (σ : List Tmpl) : List Tmpl := .var 0 :: σ.map (liftTmpl 0)

def instTmpl (σ : List Tmpl) : Tmpl → Tmpl
  | .var i => σ.getD i (.var i) | .lam b => .lam (instTmpl (liftEnvTmpl σ) b)
  | .app f a => .app (instTmpl σ f) (instTmpl σ a) | .rep c lin base => .rep c lin (instTmpl σ base)

theorem instTmpl_repValid {t : Tmpl} {σ : List Tmpl} (ht : t.repValid = true)
    (hσ : ∀ u ∈ σ, u.repValid = true) : (instTmpl σ t).repValid = true := by
  induction t generalizing σ with
  | var i =>
    simp only [instTmpl, List.getD]; cases h : σ[i]? with
    | none => rfl | some u => exact hσ u (List.mem_of_getElem? h)
  | lam _ ih =>
    apply ih ht; intro u hu; simp only [liftEnvTmpl, List.mem_cons, List.mem_map] at hu
    rcases hu with rfl | ⟨v, hv, rfl⟩
    · rfl
    · exact liftTmpl_repValid (hσ v hv) 0
  | app _ _ il ir => obtain ⟨hl, hr⟩ := Bool.and_eq_true_iff.mp ht; exact Bool.and_eq_true_iff.mpr ⟨il hl hσ, ir hr hσ⟩
  | rep _ _ _ ih => obtain ⟨hc, hb⟩ := Bool.and_eq_true_iff.mp ht; exact Bool.and_eq_true_iff.mpr ⟨hc, ih hb hσ⟩

theorem eval_instTmpl {t : Tmpl} {σ : List Tmpl} (hv : t.valid σ.length = true)
    (hσ : ∀ u ∈ σ, u.repValid = true) (ρ : EnvT) (n : Nat) :
    (instTmpl σ t).eval ρ n = t.eval (fun i => (σ.getD i (.var i)).eval ρ n) n := by
  induction t generalizing σ ρ with
  | var _ => rfl
  | lam b ih =>
    apply congrArg Term.lam
    have hlen : (liftEnvTmpl σ).length = σ.length + 1 := by simp [liftEnvTmpl]
    have hb : b.valid (σ.length + 1) = true := hv
    have hσ' : ∀ u ∈ liftEnvTmpl σ, u.repValid = true := by
      intro u hu; simp only [liftEnvTmpl, List.mem_cons, List.mem_map] at hu
      rcases hu with rfl | ⟨v, hv', rfl⟩
      · rfl
      · exact liftTmpl_repValid (hσ v hv') 0
    rw [ih (hlen ▸ hb) hσ' (up ρ)]; apply eval_congr hb; intro i hi
    cases i with
    | zero => simp [liftEnvTmpl, up, pushT, Tmpl.eval]
    | succ j =>
      have hj : j < σ.length := Nat.lt_of_succ_lt_succ hi
      simp only [liftEnvTmpl, up, pushT, List.getD, List.getElem?_cons_succ, List.getElem?_map]
      cases hget : σ[j]? with
      | none => exact absurd (List.getElem?_eq_none_iff.mp hget) (Nat.not_le_of_lt hj)
      | some v => simp only [Option.map_some, Option.getD_some]; exact eval_liftTmpl_zero (hσ v (List.mem_of_getElem? hget)) ρ n
  | app _ _ il ir => obtain ⟨hl, hr⟩ := Bool.and_eq_true_iff.mp hv; exact app_eq (il hl hσ ρ) (ir hr hσ ρ)
  | rep _ _ _ ih => obtain ⟨_, hb⟩ := Bool.and_eq_true_iff.mp hv; exact congrArg _ (ih hb hσ ρ)

-- Reduction relations (`HeadPlus`, `MacroRel`, `NoWHNF`) & Spine / Focus
def HeadPlus (t u : Term) : Prop := ∃ m v, Steps t m ∧ Limb.Height.Head m v ∧ Steps v u

theorem HeadPlus.stops (h : HeadPlus t u) (s : Limb.Height.Stops t n) :
    ∃ k, k < n ∧ Limb.Height.Stops u k := by
  obtain ⟨m, v, s1, hd, s2⟩ := h; obtain ⟨j, le1, sm⟩ := s.mono s1
  obtain ⟨i, lt, sv⟩ := sm.tail hd; obtain ⟨k, le2, su⟩ := sv.mono s2; exact ⟨k, by omega, su⟩

theorem HeadPlus.toSteps (h : HeadPlus t u) : Steps t u := by
  obtain ⟨_, _, s1, hd, s2⟩ := h; exact s1.trans (.next hd.beta s2)

theorem steps_left (p : Steps f g) : Steps (app f a) (app g a) := by
  induction p with | refl => exact .refl | next h _ ih => exact .next (.left h) ih
theorem steps_right (p : Steps a b) : Steps (app f a) (app f b) := by
  induction p with | refl => exact .refl | next h _ ih => exact .next (.right h) ih
theorem steps_body (p : Steps b b') : Steps (lam b) (lam b') := by
  induction p with | refl => exact .refl | next h _ ih => exact .next (.body h) ih

theorem HeadPlus.left (h : HeadPlus f g) : HeadPlus (app f a) (app g a) := by
  obtain ⟨m, v, s1, hd, s2⟩ := h; exact ⟨app m a, app v a, steps_left s1, .left hd, steps_left s2⟩

def MacroRel (strict : Bool) (t u : Term) : Prop := if strict then HeadPlus t u else Steps t u
theorem MacroRel.refl : MacroRel false t t := Steps.refl
theorem MacroRel.toSteps {s : Bool} (h : MacroRel s t u) : Steps t u := by
  cases s with | false => exact h | true => exact HeadPlus.toSteps h
theorem MacroRel.weaken {s1 s2 : Bool} (hle : (!s2 || s1) = true) (h : MacroRel s1 t u) : MacroRel s2 t u := by
  cases s2 with | false => exact MacroRel.toSteps h | true => cases s1 with | false => simp at hle | true => exact h
theorem MacroRel.trans {s1 s2 : Bool} (h1 : MacroRel s1 t u) (h2 : MacroRel s2 u v) : MacroRel (s1 || s2) t v := by
  cases s1 with
  | false => cases s2 with
    | false => exact Steps.trans h1 h2
    | true => obtain ⟨m, w, p1, hd, p2⟩ := h2; exact ⟨m, w, Steps.trans h1 p1, hd, p2⟩
  | true => obtain ⟨m, w, p1, hd, p2⟩ := h1; exact ⟨m, w, p1, hd, Steps.trans p2 (MacroRel.toSteps h2)⟩
theorem MacroRel.left {s : Bool} (h : MacroRel s f g) : MacroRel s (app f a) (app g a) := by
  cases s with | false => exact steps_left h | true => exact HeadPlus.left h
theorem MacroRel.right {s : Bool} (h : MacroRel s a b) : MacroRel false (app f a) (app f b) :=
  steps_right (MacroRel.toSteps h)
theorem MacroRel.body {s : Bool} (h : MacroRel s b b') : MacroRel false (lam b) (lam b') :=
  steps_body (MacroRel.toSteps h)

def NoWHNF (t : Term) : Prop := ∀ k, ¬ Limb.Height.Stops t k

theorem indHead_noWHNF (P : Nat → Term) (step : Nat → Nat)
    (h : ∀ n, ∃ u, HeadPlus (P n) u ∧ Spine (P (step n)) u) (n : Nat) : NoWHNF (P n) := by
  intro k; induction k using Nat.strongRecOn generalizing n with
  | ind k ih =>
    intro hs; obtain ⟨u, hp, hsp⟩ := h n
    obtain ⟨j, hlt, hsu⟩ := hp.stops hs; obtain ⟨i, hle, hsp'⟩ := hsp.project hsu
    exact ih i (Nat.lt_of_le_of_lt hle hlt) (step n) hsp'

theorem noWHNF_reject (h : NoWHNF b) (sel : Limb.Recurrence.Needs u k v) (sp : Spine b u) :
    ¬ HasNormalForm v := by
  rintro ⟨x, p, nf⟩; obtain ⟨y, q, ny, _⟩ := Limb.Recurrence.project sel p nf
  obtain ⟨m, sm⟩ := Limb.Height.standard ⟨y, q, ny⟩; obtain ⟨j, _, sj⟩ := sp.project sm; exact h j sj

def spineTmpl : Tmpl → Path → Option Tmpl
  | t, [] => some t | .app f _, false :: q => spineTmpl f q | _, _ => none

theorem spineTmpl_sound {t u : Tmpl} {p : Path} (h : spineTmpl t p = some u)
    (ρ : EnvT) (n : Nat) : Spine (u.eval ρ n) (t.eval ρ n) := by
  induction p generalizing t with
  | nil => simp only [spineTmpl, Option.some.injEq] at h; subst h; exact .here
  | cons b q ih =>
    cases b with
    | true => cases t <;> simp [spineTmpl] at h
    | false => cases t with | app _ _ => exact .left (ih h) | _ => simp [spineTmpl] at h

def neutralTmpl : Tmpl → Bool | .var _ => true | .app f _ => neutralTmpl f | _ => false
theorem neutralTmpl_sound {t : Tmpl} (h : neutralTmpl t = true) (n : Nat) :
    Limb.Recurrence.Neutral (t.eval idEnv n) := by
  induction t with | var _ => exact .var | app _ _ il _ => exact .ap (il h) | _ => simp [neutralTmpl] at h

def focusTmpl : Tmpl → Path → Option Tmpl
  | t, [] => some t | .lam b, false :: q => focusTmpl b q
  | .app f a, true :: q => if neutralTmpl f then focusTmpl a q else none
  | .app f _, false :: q => if neutralTmpl f then focusTmpl f q else none
  | _, _ => none

theorem focusTmpl_sound {t u : Tmpl} {p : Path} (h : focusTmpl t p = some u) (n : Nat) :
    Limb.Recurrence.Needs (u.eval idEnv n) p.length (t.eval idEnv n) := by
  induction p generalizing t with
  | nil => simp only [focusTmpl, Option.some.injEq] at h; subst h; exact .here
  | cons b q ih =>
    cases t with
    | lam _ => cases b with | true => simp [focusTmpl] at h | false => simp only [Tmpl.eval, up_idEnv, List.length_cons]; exact .under (ih h)
    | app _ _ =>
      cases b with
      | true =>
        simp only [focusTmpl] at h
        split at h
        · rename_i hnf; exact .arg (neutralTmpl_sound hnf n) (ih h)
        · cases h
      | false =>
        simp only [focusTmpl] at h
        split at h
        · rename_i hnf; exact .funPart (neutralTmpl_sound hnf n) (ih h)
        · cases h
    | _ => cases b <;> simp [focusTmpl] at h

-- Pure syntactic symbolic proof engine (`runOps`) and soundness
structure MacroRule where
  strict : Bool
  arity : Nat
  lhs : Tmpl
  rhs : Tmpl

def MacroRule.instN (r : MacroRule) (k : Lin) : MacroRule := ⟨r.strict, r.arity, r.lhs.substN k, r.rhs.substN k⟩
def RuleAt (n : Nat) (r : MacroRule) : Prop := ∀ ρ, MacroRel r.strict (r.lhs.eval ρ n) (r.rhs.eval ρ n)

structure VerifiedRule where
  rule : MacroRule
  lhsOk : rule.lhs.valid rule.arity = true
  rhsOk : rule.rhs.valid rule.arity = true
  holds : ∀ n, RuleAt n rule

inductive Op where
  | b (p : Path) | h (p : Path) | u (p : Path) | f (p : Path) (cIdx : Nat)
  | z (p : Path) (intro : Option Nat) | s (p : Path) (split : Option Lin)
  | m (p : Path) (rIdx : Nat) (k : Lin) | c (p : Path) (ihIdx : Nat)

def opPath : Op → Path | .b p | .h p | .u p | .f p _ | .z p _ | .s p _ | .m p _ _ | .c p _ => p

def unliftTmpl (cut d : Nat) : Tmpl → Option Tmpl
  | .var i => if i < cut then some (.var i) else if i < cut + d then none else some (.var (i - d))
  | .lam b => (unliftTmpl (cut + 1) d b).map .lam
  | .app f a => do return .app (← unliftTmpl cut d f) (← unliftTmpl cut d a)
  | .rep c lin base => (unliftTmpl cut d base).map (.rep c lin)

def matchHole (d : Nat) : Term → Tmpl → Option Tmpl
  | .var i, sub => if i == d then unliftTmpl 0 d sub else none
  | .lam pb, .lam sb => matchHole (d + 1) pb sb
  | .app pf pa, .app sf sa => match matchHole d pf sf with | some x => some x | none => matchHole d pa sa
  | _, _ => none

def matchTmplAux (d : Nat) (env : Array (Option Tmpl)) : Tmpl → Tmpl → Option (Array (Option Tmpl))
  | .var i, sub =>
    if i < d then if sub == .var i then some env else none
    else do
      let idx := i - d; let u ← unliftTmpl 0 d sub
      match env[idx]? with
      | none => none | some none => some (env.set! idx (some u))
      | some (some prev) => if prev == u then some env else none
  | .lam pb, .lam sb => matchTmplAux (d + 1) env pb sb
  | .app pf pa, .app sf sa => do matchTmplAux d (← matchTmplAux d env pf sf) pa sa
  | .rep pc pl pb, .rep sc sl sb => if pc == sc && pl == sl then matchTmplAux d env pb sb else none
  | _, _ => none

def matchRule (arity : Nat) (lhs sub : Tmpl) : Option (List Tmpl) :=
  match matchTmplAux 0 (Array.replicate arity none) lhs sub with
  | none => none
  | some env =>
    match env.toList.mapM id with
    | none => none
    | some σ => if σ.length == arity && σ.all Tmpl.repValid && instTmpl σ lhs == sub then some σ else none

theorem matchRule_ok {arity : Nat} {lhs sub : Tmpl} {σ : List Tmpl}
    (h : matchRule arity lhs sub = some σ) :
    σ.length = arity ∧ (∀ u ∈ σ, u.repValid = true) ∧ instTmpl σ lhs = sub := by
  unfold matchRule at h
  cases h1 : matchTmplAux 0 (Array.replicate arity none) lhs sub with
  | none => simp [h1] at h
  | some env =>
    simp only [h1] at h; cases h2 : env.toList.mapM id with
    | none => simp [h2] at h
    | some xs =>
      simp only [h2] at h; split at h <;> try (cases h; done)
      rename_i hcond; cases Option.some.inj h
      simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hcond
      exact ⟨hcond.1.1, hcond.1.2, hcond.2⟩

def applyRoot (ctxs : Array Term) (rules ihs : Array MacroRule) (op : Op) (t : Tmpl) : Option (Tmpl × Bool) :=
  match op with
  | .b _ => match t with | .app (.lam body) arg => some (substTmpl 0 arg body, false) | _ => none
  | .h _ => match t with | .app (.lam body) arg => some (substTmpl 0 arg body, true) | _ => none
  | .u _ => match t with
    | .rep c ⟨a, b + 1⟩ base => if inScope 1 c then some (substTmpl 0 (.rep c ⟨a, b⟩ base) (enterTmpl c), false) else none
    | _ => none
  | .f _ ci => match ctxs[ci]? with
    | none => none
    | some c =>
      if inScope 1 c then match matchHole 0 c t with
        | none => none
        | some inner =>
          if inner.repValid && (substTmpl 0 inner (enterTmpl c) == t) then
            match inner with
            | .rep c' ⟨a, b⟩ base => if c' == c then some (.rep c ⟨a, b + 1⟩ base, false) else some (.rep c ⟨0, 1⟩ inner, false)
            | _ => some (.rep c ⟨0, 1⟩ inner, false)
          else none
      else none
  | .z _ none => match t with | .rep _ ⟨0, 0⟩ base => some (base, false) | _ => none
  | .z _ (some ci) => match ctxs[ci]? with
    | none => none | some c => if inScope 1 c then some (.rep c ⟨0, 0⟩ t, false) else none
  | .s _ none => match t with
    | .rep c1 l1 (.rep c2 l2 base) => if c1 == c2 then some (.rep c1 ⟨l1.a + l2.a, l1.b + l2.b⟩ base, false) else none
    | _ => none
  | .s _ (some l1) => match t with
    | .rep c l base => if l1.a ≤ l.a && l1.b ≤ l.b then some (.rep c l1 (.rep c ⟨l.a - l1.a, l.b - l1.b⟩ base), false) else none
    | _ => none
  | .m _ rIdx k => match rules[rIdx]? with
    | none => none
    | some r => let r' := r.instN k; match matchRule r'.arity r'.lhs t with
      | none => none | some σ => some (instTmpl σ r'.rhs, r'.strict)
  | .c _ ihIdx => match ihs[ihIdx]? with
    | none => none
    | some r => match matchRule r.arity r.lhs t with
      | none => none | some σ => some (instTmpl σ r.rhs, r.strict)

def applyAt (ctxs : Array Term) (rules ihs : Array MacroRule) (op : Op) : Path → Tmpl → Option (Tmpl × Bool)
  | [], t => applyRoot ctxs rules ihs op t
  | false :: q, .app f a => match applyAt ctxs rules ihs op q f with | some (f', s) => some (.app f' a, s) | none => none
  | true :: q, .app f a => match applyAt ctxs rules ihs op q a with | some (a', _) => some (.app f a', false) | none => none
  | false :: q, .lam b => match applyAt ctxs rules ihs op q b with | some (b', _) => some (.lam b', false) | none => none
  | _, _ => none

def okOp : Op → Bool → Bool | .h _, s => s | _, _ => true

def runOps (ctxs : Array Term) (rules ihs : Array MacroRule) : List Op → Tmpl → Option (Tmpl × Bool)
  | [], t => some (t, false)
  | op :: rest, t =>
    match applyAt ctxs rules ihs op (opPath op) t with
    | none => none
    | some (t1, s1) =>
      if okOp op s1 then match runOps ctxs rules ihs rest t1 with
        | none => none | some (t2, s2) => some (t2, s1 || s2)
      else none

theorem applyRoot_sound {ctxs : Array Term} {rules ihs : Array MacroRule}
    {op : Op} {t out : Tmpl} {strict : Bool} {n : Nat}
    (ht : t.repValid = true) (h : applyRoot ctxs rules ihs op t = some (out, strict))
    (hrules : ∀ (i : Nat) r, rules[i]? = some r → r.lhs.valid r.arity = true ∧ r.rhs.valid r.arity = true ∧ ∀ m, RuleAt m r)
    (hihs : ∀ (i : Nat) r, ihs[i]? = some r → r.lhs.valid r.arity = true ∧ r.rhs.valid r.arity = true ∧ RuleAt n r) :
    out.repValid = true ∧ ∀ ρ, MacroRel strict (t.eval ρ n) (out.eval ρ n) := by
  cases op with
  | b _ =>
    cases t with
    | app f a => cases f with
      | lam body =>
        simp only [applyRoot] at h; cases h
        obtain ⟨hb, ha⟩ := Bool.and_eq_true_iff.mp ht; change body.repValid = true at hb
        refine ⟨substTmpl_repValid hb ha 0, fun ρ => ?_⟩
        change Steps (app (lam (body.eval (up ρ) n)) (a.eval ρ n)) ((substTmpl 0 a body).eval ρ n)
        rw [← eval_betaTmpl hb ha ρ n]; exact .next .root .refl
      | _ => simp [applyRoot] at h
    | _ => simp [applyRoot] at h
  | h _ =>
    cases t with
    | app f a => cases f with
      | lam body =>
        simp only [applyRoot] at h; cases h
        obtain ⟨hb, ha⟩ := Bool.and_eq_true_iff.mp ht; change body.repValid = true at hb
        refine ⟨substTmpl_repValid hb ha 0, fun ρ => ?_⟩
        change HeadPlus (app (lam (body.eval (up ρ) n)) (a.eval ρ n)) ((substTmpl 0 a body).eval ρ n)
        rw [← eval_betaTmpl hb ha ρ n]; exact ⟨_, _, .refl, .root, .refl⟩
      | _ => simp [applyRoot] at h
    | _ => simp [applyRoot] at h
  | u _ =>
    cases t with
    | rep c lin base => cases lin with | mk a b => cases b with
      | zero => simp [applyRoot] at h
      | succ b =>
        simp only [applyRoot] at h; split at h <;> try (cases h; done)
        rename_i hc; cases h
        obtain ⟨_, hb⟩ := Bool.and_eq_true_iff.mp ht
        have hi : (Tmpl.rep c ⟨a, b⟩ base).repValid = true := Bool.and_eq_true_iff.mpr ⟨hc, hb⟩
        refine ⟨substTmpl_repValid (enterTmpl_repValid c) hi 0, fun ρ => ?_⟩
        rw [eval_substTmpl_enter hc hi ρ n]
        change Steps (iterCtx c (a * n + (b + 1)) (Tmpl.eval ρ n base)) (subst 0 (iterCtx c (a * n + b) (Tmpl.eval ρ n base)) c)
        have hidx : a * n + (b + 1) = (a * n + b) + 1 := by omega
        rw [hidx, iterCtx]; exact .refl
    | _ => simp [applyRoot] at h
  | f _ ci =>
    simp only [applyRoot] at h; cases hci : ctxs[ci]? with
    | none => simp [hci] at h
    | some c =>
      simp only [hci] at h; split at h <;> try (cases h; done)
      rename_i hc
      cases hm : matchHole 0 c t with
      | none => simp [hm] at h
      | some inner =>
        simp only [hm] at h; split at h <;> try (cases h; done)
        rename_i hcond
        simp only [Bool.and_eq_true, beq_iff_eq] at hcond; obtain ⟨hi, hsub⟩ := hcond
        cases inner with
        | rep c' lin base => cases lin with | mk a b =>
          simp only at h; split at h
          · rename_i hcc; cases h; have hceq : c' = c := (beq_iff_eq ..).mp hcc; subst hceq
            obtain ⟨_, hb⟩ := Bool.and_eq_true_iff.mp hi
            refine ⟨Bool.and_eq_true_iff.mpr ⟨hc, hb⟩, fun ρ => ?_⟩
            rw [← hsub, eval_substTmpl_enter hc hi ρ n]
            change Steps (subst 0 (iterCtx c' (a * n + b) (Tmpl.eval ρ n base)) c') (iterCtx c' (a * n + (b + 1)) (Tmpl.eval ρ n base))
            have hidx : a * n + (b + 1) = (a * n + b) + 1 := by omega
            rw [hidx, iterCtx]; exact .refl
          · cases h; refine ⟨Bool.and_eq_true_iff.mpr ⟨hc, hi⟩, fun ρ => ?_⟩
            rw [← hsub, eval_substTmpl_enter hc hi ρ n]; change Steps (subst 0 _ c) (iterCtx c (0 * n + 1) _); simp [iterCtx]; exact .refl
        | _ =>
          cases h; refine ⟨Bool.and_eq_true_iff.mpr ⟨hc, hi⟩, fun ρ => ?_⟩
          rw [← hsub, eval_substTmpl_enter hc hi ρ n]; change Steps (subst 0 _ c) (iterCtx c (0 * n + 1) _); simp [iterCtx]; exact .refl
  | z _ intro => cases intro with
    | none => cases t with
      | rep c lin base => cases lin with | mk a b => cases a with
        | succ _ => simp [applyRoot] at h
        | zero => cases b with
          | succ _ => simp [applyRoot] at h
          | zero =>
            simp only [applyRoot] at h; cases h; obtain ⟨_, hb⟩ := Bool.and_eq_true_iff.mp ht
            refine ⟨hb, fun ρ => ?_⟩; change Steps (iterCtx c (0 * n + 0) (Tmpl.eval ρ n out)) (Tmpl.eval ρ n out); simp [iterCtx]; exact .refl
      | _ => simp [applyRoot] at h
    | some ci =>
      simp only [applyRoot] at h; cases hci : ctxs[ci]? with
      | none => simp [hci] at h
      | some c =>
        simp only [hci] at h; split at h <;> try (cases h; done)
        rename_i hc; cases h
        refine ⟨Bool.and_eq_true_iff.mpr ⟨hc, ht⟩, fun ρ => ?_⟩
        change Steps (Tmpl.eval ρ n t) (iterCtx c (0 * n + 0) (Tmpl.eval ρ n t)); simp [iterCtx]; exact .refl
  | s _ sp => cases sp with
    | none => cases t with
      | rep c1 l1 inner => cases inner with
        | rep c2 l2 base =>
          simp only [applyRoot] at h; split at h <;> try (cases h; done)
          rename_i hcc; cases h
          have hceq : c1 = c2 := (beq_iff_eq ..).mp hcc; subst hceq
          obtain ⟨hc1, h2⟩ := Bool.and_eq_true_iff.mp ht; obtain ⟨_, hb⟩ := Bool.and_eq_true_iff.mp h2
          refine ⟨Bool.and_eq_true_iff.mpr ⟨hc1, hb⟩, fun ρ => ?_⟩
          change Steps (iterCtx c1 (l1.eval n) (iterCtx c1 (l2.eval n) (Tmpl.eval ρ n base)))
            (iterCtx c1 ((l1.a + l2.a) * n + (l1.b + l2.b)) (Tmpl.eval ρ n base))
          rw [← iterCtx_add]
          have hidx : l1.eval n + l2.eval n = (l1.a + l2.a) * n + (l1.b + l2.b) := by simp only [Lin.eval, Nat.add_mul]; omega
          rw [hidx]; exact .refl
        | _ => simp [applyRoot] at h
      | _ => simp [applyRoot] at h
    | some l1 => cases t with
      | rep c l base =>
        simp only [applyRoot] at h; split at h <;> try (cases h; done)
        rename_i hle; cases h
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hle; obtain ⟨hc, hb⟩ := Bool.and_eq_true_iff.mp ht
        refine ⟨Bool.and_eq_true_iff.mpr ⟨hc, Bool.and_eq_true_iff.mpr ⟨hc, hb⟩⟩, fun ρ => ?_⟩
        change Steps (iterCtx c (l.eval n) (Tmpl.eval ρ n base))
          (iterCtx c (l1.eval n) (iterCtx c ((l.a - l1.a) * n + (l.b - l1.b)) (Tmpl.eval ρ n base)))
        rw [← iterCtx_add]
        have hidx : l.eval n = l1.eval n + ((l.a - l1.a) * n + (l.b - l1.b)) := by
          simp only [Lin.eval]; have : l1.a * n + (l.a - l1.a) * n = l.a * n := by rw [← Nat.add_mul, Nat.add_sub_cancel' hle.1]
          omega
        rw [hidx]; exact .refl
      | _ => simp [applyRoot] at h
  | m _ rIdx k =>
    simp only [applyRoot] at h; cases hr : rules[rIdx]? with
    | none => simp [hr] at h
    | some r =>
      simp only [hr] at h; cases hm : matchRule (r.instN k).arity (r.instN k).lhs t with
      | none => simp [hm] at h
      | some σ =>
        simp only [hm] at h; cases h; obtain ⟨hlen, hσ, heq⟩ := matchRule_ok hm
        obtain ⟨hlOk, hrOk, hholds⟩ := hrules rIdx r hr
        have hlOk' : (r.instN k).lhs.valid σ.length = true := hlen ▸ Tmpl.substN_valid hlOk k
        have hrOk' : (r.instN k).rhs.valid σ.length = true := hlen ▸ Tmpl.substN_valid hrOk k
        refine ⟨instTmpl_repValid (Tmpl.valid_repValid hrOk') hσ, fun ρ => ?_⟩
        rw [← heq, eval_instTmpl hlOk' hσ ρ n, eval_instTmpl hrOk' hσ ρ n]
        simp only [MacroRule.instN, Tmpl.eval_substN]; exact hholds (k.eval n) _
  | c _ ihIdx =>
    simp only [applyRoot] at h; cases hr : ihs[ihIdx]? with
    | none => simp [hr] at h
    | some r =>
      simp only [hr] at h; cases hm : matchRule r.arity r.lhs t with
      | none => simp [hm] at h
      | some σ =>
        simp only [hm] at h; cases h; obtain ⟨hlen, hσ, heq⟩ := matchRule_ok hm
        obtain ⟨hlOk, hrOk, hholds⟩ := hihs ihIdx r hr
        have hlOk' : r.lhs.valid σ.length = true := hlen ▸ hlOk
        have hrOk' : r.rhs.valid σ.length = true := hlen ▸ hrOk
        refine ⟨instTmpl_repValid (Tmpl.valid_repValid hrOk') hσ, fun ρ => ?_⟩
        rw [← heq, eval_instTmpl hlOk' hσ ρ n, eval_instTmpl hrOk' hσ ρ n]; exact hholds _

theorem applyAt_sound {ctxs : Array Term} {rules ihs : Array MacroRule}
    {op : Op} {p : Path} {t out : Tmpl} {strict : Bool} {n : Nat}
    (ht : t.repValid = true) (h : applyAt ctxs rules ihs op p t = some (out, strict))
    (hrules : ∀ (i : Nat) r, rules[i]? = some r → r.lhs.valid r.arity = true ∧ r.rhs.valid r.arity = true ∧ ∀ m, RuleAt m r)
    (hihs : ∀ (i : Nat) r, ihs[i]? = some r → r.lhs.valid r.arity = true ∧ r.rhs.valid r.arity = true ∧ RuleAt n r) :
    out.repValid = true ∧ ∀ ρ, MacroRel strict (t.eval ρ n) (out.eval ρ n) := by
  induction p generalizing t out strict with
  | nil => exact applyRoot_sound ht h hrules hihs
  | cons b q ih =>
    cases t with
    | app f a =>
      obtain ⟨hf, ha⟩ := Bool.and_eq_true_iff.mp ht
      cases b with
      | false =>
        simp only [applyAt] at h; cases h1 : applyAt ctxs rules ihs op q f with
        | none => simp [h1] at h
        | some p1 => simp only [h1] at h; cases h; obtain ⟨hv, hp⟩ := ih hf h1; exact ⟨Bool.and_eq_true_iff.mpr ⟨hv, ha⟩, fun ρ => (hp ρ).left⟩
      | true =>
        simp only [applyAt] at h; cases h1 : applyAt ctxs rules ihs op q a with
        | none => simp [h1] at h
        | some p1 => simp only [h1] at h; cases h; obtain ⟨hv, hp⟩ := ih ha h1; exact ⟨Bool.and_eq_true_iff.mpr ⟨hf, hv⟩, fun ρ => (hp ρ).right⟩
    | lam body =>
      cases b with
      | true => simp [applyAt] at h
      | false =>
        change body.repValid = true at ht
        simp only [applyAt] at h; cases h1 : applyAt ctxs rules ihs op q body with
        | none => simp [h1] at h
        | some p1 => simp only [h1] at h; cases h; obtain ⟨hv, hp⟩ := ih ht h1; exact ⟨hv, fun ρ => (hp (up ρ)).body⟩
    | _ => cases b <;> simp [applyAt] at h

theorem runOps_sound {ctxs : Array Term} {rules ihs : Array MacroRule}
    {ops : List Op} {t out : Tmpl} {strict : Bool} {n : Nat}
    (ht : t.repValid = true) (h : runOps ctxs rules ihs ops t = some (out, strict))
    (hrules : ∀ (i : Nat) r, rules[i]? = some r → r.lhs.valid r.arity = true ∧ r.rhs.valid r.arity = true ∧ ∀ m, RuleAt m r)
    (hihs : ∀ (i : Nat) r, ihs[i]? = some r → r.lhs.valid r.arity = true ∧ r.rhs.valid r.arity = true ∧ RuleAt n r) :
    out.repValid = true ∧ ∀ ρ, MacroRel strict (t.eval ρ n) (out.eval ρ n) := by
  induction ops generalizing t out strict with
  | nil => cases h; exact ⟨ht, fun _ => .refl⟩
  | cons op rest ih =>
    simp only [runOps] at h; cases h1 : applyAt ctxs rules ihs op (opPath op) t with
    | none => simp [h1] at h
    | some p1 =>
      obtain ⟨t1, s1⟩ := p1; simp only [h1] at h
      split at h <;> try (cases h; done)
      cases h2 : runOps ctxs rules ihs rest t1 with
      | none => simp [h2] at h
      | some p2 =>
        obtain ⟨t2, s2⟩ := p2; simp only [h2] at h; cases h
        obtain ⟨hv1, hp1⟩ := applyAt_sound ht h1 hrules hihs
        obtain ⟨hv2, hp2⟩ := ih hv1 h2
        exact ⟨hv2, fun ρ => (hp1 ρ).trans (hp2 ρ)⟩

-- Inductive rule provers: `proveInd` (`Nat.rec`) and `proveInd2` (`Nat.strongRecOn`)
theorem rules_array_ok (rules : Array VerifiedRule) :
    ∀ (i : Nat) r, (rules.map VerifiedRule.rule)[i]? = some r →
      r.lhs.valid r.arity = true ∧ r.rhs.valid r.arity = true ∧ ∀ m, RuleAt m r := by
  intro i r h; rw [Array.getElem?_map] at h
  cases hget : rules[i]? with
  | none => simp [hget] at h
  | some vr => simp only [hget, Option.map_some, Option.some.injEq] at h; subst h; exact ⟨vr.lhsOk, vr.rhsOk, vr.holds⟩

/-- Prove `∀ n ρ, MacroRel strict (lhs.eval ρ n) (rhs.eval ρ n)` by `Nat.rec`. -/
def proveInd (ctxs : Array Term) (rules : Array VerifiedRule)
    (strict : Bool) (arity : Nat) (lhs rhs : Tmpl) (baseOps stepOps : List Op) : Option VerifiedRule :=
  if hLR : lhs.valid arity = true ∧ rhs.valid arity = true then
    let r : MacroRule := ⟨strict, arity, lhs, rhs⟩; let rArr := rules.map VerifiedRule.rule
    match h0 : runOps ctxs rArr #[] baseOps (lhs.substN ⟨0, 0⟩),
          h1 : runOps ctxs rArr #[r] stepOps (lhs.substN ⟨1, 1⟩) with
    | some (out0, s0), some (out1, s1) =>
      if hok : out0 = rhs.substN ⟨0, 0⟩ ∧ (!strict || s0) = true ∧ out1 = rhs.substN ⟨1, 1⟩ ∧ (!strict || s1) = true then
        some ⟨r, hLR.1, hLR.2, fun n => by
          induction n with
          | zero =>
            intro ρ
            have ⟨_, hp⟩ := runOps_sound (Tmpl.valid_repValid (Tmpl.substN_valid hLR.1 ⟨0, 0⟩))
              h0 (rules_array_ok rules) (fun _ _ h => by simp at h) (n := 0)
            have hstep := (hp ρ).weaken hok.2.1; rw [hok.1, Tmpl.eval_substN, Tmpl.eval_substN] at hstep
            simpa [Lin.eval] using hstep
          | succ m ih =>
            intro ρ
            have hih : ∀ (i : Nat) r', (#[r] : Array MacroRule)[i]? = some r' →
                r'.lhs.valid r'.arity = true ∧ r'.rhs.valid r'.arity = true ∧ RuleAt m r' := by
              intro i r' hi; cases i with
              | zero => simp only [show (#[r] : Array MacroRule)[0]? = some r from rfl, Option.some.injEq] at hi; subst hi; exact ⟨hLR.1, hLR.2, ih⟩
              | succ j => have hnone : (#[r] : Array MacroRule)[j + 1]? = none := Array.getElem?_eq_none (by simp); rw [hnone] at hi; cases hi
            have ⟨_, hp⟩ := runOps_sound (Tmpl.valid_repValid (Tmpl.substN_valid hLR.1 ⟨1, 1⟩))
              h1 (rules_array_ok rules) hih (n := m)
            have hstep := (hp ρ).weaken hok.2.2.2; rw [hok.2.2.1, Tmpl.eval_substN, Tmpl.eval_substN] at hstep
            simpa [Lin.eval, Nat.one_mul] using hstep⟩
      else none
    | _, _ => none
  else none

/-- Prove `∀ n ρ, MacroRel strict (lhs.eval ρ n) (rhs.eval ρ n)` by `Nat.strongRecOn`. -/
def proveInd2 (ctxs : Array Term) (rules : Array VerifiedRule)
    (strict : Bool) (arity : Nat) (lhs rhs : Tmpl) (base0Ops base1Ops stepOps : List Op) : Option VerifiedRule :=
  if hLR : lhs.valid arity = true ∧ rhs.valid arity = true then
    let r : MacroRule := ⟨strict, arity, lhs, rhs⟩; let r1 := r.instN ⟨1, 1⟩; let rArr := rules.map VerifiedRule.rule
    match h0 : runOps ctxs rArr #[] base0Ops (lhs.substN ⟨0, 0⟩),
          h1 : runOps ctxs rArr #[] base1Ops (lhs.substN ⟨0, 1⟩),
          h2 : runOps ctxs rArr #[r, r1] stepOps (lhs.substN ⟨1, 2⟩) with
    | some (out0, s0), some (out1, s1), some (out2, s2) =>
      if hok : out0 = rhs.substN ⟨0, 0⟩ ∧ (!strict || s0) = true ∧ out1 = rhs.substN ⟨0, 1⟩ ∧
          (!strict || s1) = true ∧ out2 = rhs.substN ⟨1, 2⟩ ∧ (!strict || s2) = true then
        some ⟨r, hLR.1, hLR.2, fun n => by
          induction n using Nat.strongRecOn with
          | ind n ih => cases n with
            | zero =>
              intro ρ
              have ⟨_, hp⟩ := runOps_sound (Tmpl.valid_repValid (Tmpl.substN_valid hLR.1 ⟨0, 0⟩))
                h0 (rules_array_ok rules) (fun _ _ h => by simp at h) (n := 0)
              have hstep := (hp ρ).weaken hok.2.1; rw [hok.1, Tmpl.eval_substN, Tmpl.eval_substN] at hstep
              simpa [Lin.eval] using hstep
            | succ m => cases m with
              | zero =>
                intro ρ
                have ⟨_, hp⟩ := runOps_sound (Tmpl.valid_repValid (Tmpl.substN_valid hLR.1 ⟨0, 1⟩))
                  h1 (rules_array_ok rules) (fun _ _ h => by simp at h) (n := 0)
                have hstep := (hp ρ).weaken hok.2.2.2.1; rw [hok.2.2.1, Tmpl.eval_substN, Tmpl.eval_substN] at hstep
                simpa [Lin.eval] using hstep
              | succ k =>
                intro ρ
                have hih : ∀ (i : Nat) r', (#[r, r1] : Array MacroRule)[i]? = some r' →
                    r'.lhs.valid r'.arity = true ∧ r'.rhs.valid r'.arity = true ∧ RuleAt k r' := by
                  intro i r' hi; cases i with
                  | zero => simp only [show (#[r, r1] : Array MacroRule)[0]? = some r from rfl, Option.some.injEq] at hi; subst hi; exact ⟨hLR.1, hLR.2, ih k (by omega)⟩
                  | succ j => cases j with
                    | zero =>
                      simp only [show (#[r, r1] : Array MacroRule)[1]? = some r1 from rfl, Option.some.injEq] at hi
                      subst hi; refine ⟨Tmpl.substN_valid hLR.1 ⟨1, 1⟩, Tmpl.substN_valid hLR.2 ⟨1, 1⟩, fun ρ' => ?_⟩
                      simp only [r1, MacroRule.instN, Tmpl.eval_substN, Lin.eval, Nat.one_mul]; exact ih (k + 1) (by omega) ρ'
                    | succ m' => have hnone : (#[r, r1] : Array MacroRule)[m' + 2]? = none := Array.getElem?_eq_none (by simp); rw [hnone] at hi; cases hi
                have ⟨_, hp⟩ := runOps_sound (Tmpl.valid_repValid (Tmpl.substN_valid hLR.1 ⟨1, 2⟩))
                  h2 (rules_array_ok rules) hih (n := k)
                have hstep := (hp ρ).weaken hok.2.2.2.2.2; rw [hok.2.2.2.2.1, Tmpl.eval_substN, Tmpl.eval_substN] at hstep
                simpa [Lin.eval, Nat.one_mul] using hstep⟩
      else none
    | _, _, _ => none
  else none

inductive RuleSpec where
  | ind1 (strict : Bool) (arity : Nat) (lhs rhs : Tmpl) (baseOps stepOps : List Op)
  | ind2 (strict : Bool) (arity : Nat) (lhs rhs : Tmpl) (base0Ops base1Ops stepOps : List Op)

def verifyRules (ctxs : Array Term) : List RuleSpec → Array VerifiedRule → Option (Array VerifiedRule)
  | [], acc => some acc
  | .ind1 s ar l r bo so :: rest, acc => do verifyRules ctxs rest (acc.push (← proveInd ctxs acc s ar l r bo so))
  | .ind2 s ar l r b0 b1 so :: rest, acc => do verifyRules ctxs rest (acc.push (← proveInd2 ctxs acc s ar l r b0 b1 so))

-- Main verifier: `IH` (Head descent) and `IR` (Structural recurrence)
def verifyInd (t : Term) (head : Bool) (pre : List Path) (required left : Path)
    (ctxs : Array Term) (ruleSpecs : List RuleSpec) (stateP : Tmpl) (n0 : Nat)
    (step : Lin) (mainOps : List Op) (pos : Path) : Option (PLift (¬ HasNormalForm t)) := do
  let ⟨v, hw⟩ ← walk t pre
  let sel ← focus false 0 v required
  guard (head || left.isEmpty)
  let ⟨b, sp⟩ ← spine sel.node left
  if hvi : stateP.repValid = true ∧ stateP.eval idEnv n0 = b then
    let rules ← verifyRules ctxs ruleSpecs #[]
    match hrun : runOps ctxs (rules.map VerifiedRule.rule) #[] mainOps stateP with
    | none => none
    | some (out, strict) =>
      match head with
      | true =>
        match hsp : spineTmpl out pos with
        | some target =>
          if hok : strict = true ∧ target = stateP.substN step then
            return ⟨backwards hw (noWHNF_reject (by
              rw [← hvi.2]
              exact indHead_noWHNF (fun n => stateP.eval idEnv n) (fun n => step.eval n) (fun n => by
                have ⟨_, hp⟩ := runOps_sound hvi.1 hrun (rules_array_ok rules) (fun _ _ h => by simp at h) (n := n)
                have hhp : HeadPlus (stateP.eval idEnv n) (out.eval idEnv n) := by
                  have := hp idEnv; simp only [MacroRel, hok.1, ↓reduceIte] at this; exact this
                have hsp' := spineTmpl_sound hsp idEnv n; rw [hok.2, Tmpl.eval_substN] at hsp'
                exact ⟨out.eval idEnv n, hhp, hsp'⟩) n0) sel.raw sp)⟩
          else none
        | none => none
      | false =>
        match hfoc : focusTmpl out pos with
        | some target =>
          if hok : b = sel.node ∧ pos.length > 0 ∧ target = stateP.substN step then
            return ⟨backwards hw (by
              have hno : ¬ HasNormalForm (stateP.eval idEnv n0) :=
                Limb.Recurrence.endless (fun n => stateP.eval idEnv n) (fun n => by
                  have ⟨_, hp⟩ := runOps_sound hvi.1 hrun (rules_array_ok rules) (fun _ _ h => by simp at h) (n := n)
                  have hst := (hp idEnv).toSteps; have hnd := focusTmpl_sound hfoc n
                  rw [hok.2.2, Tmpl.eval_substN] at hnd
                  cases hlen : pos.length with
                  | zero => have := hok.2.1; omega
                  | succ k => rw [hlen] at hnd; exact ⟨step.eval n, out.eval idEnv n, k, hst, hnd⟩) n0
              rintro ⟨x, p, nf⟩; obtain ⟨y, q, ny, _⟩ := Limb.Recurrence.project sel.raw p nf
              rw [← hok.1, ← hvi.2] at q; exact hno ⟨y, q, ny⟩)⟩
          else none
        | none => none
  else none

-- Parsers, `verifyIndTerm` (for `BlcVerify.lean` `BInd`), `checkLine`, `audit`
def parseTermDyn (s : String) : Option Term := do
  let cs := s.toList
  let (t, []) ← parseTermAux (cs.length + 1) cs | none
  return t

def takeNat (cs : List Char) : Option (Nat × List Char) := do
  let ds := cs.takeWhile Char.isDigit; guard (!ds.isEmpty)
  return (← (String.ofList ds).toNat?, cs.dropWhile Char.isDigit)

def parseTmplAux (ctxs : Array Term) : Nat → List Char → Option (Tmpl × List Char)
  | 0, _ => none
  | k + 1, 'l' :: cs => do let (b, r) ← parseTmplAux ctxs k cs; return (.lam b, r)
  | k + 1, 'a' :: cs => do let (f, mid) ← parseTmplAux ctxs k cs; let (a, r) ← parseTmplAux ctxs k mid; return (.app f a, r)
  | _ + 1, 'v' :: cs => do let (i, r) ← takeNat cs; return (.var i, r)
  | k + 1, 'r' :: cs => do
    let (ci, ':' :: cs1) ← takeNat cs | none
    let (a, ':' :: cs2) ← takeNat cs1 | none
    let (b, ':' :: cs3) ← takeNat cs2 | none
    let some c := ctxs[ci]? | none
    let (base, r) ← parseTmplAux ctxs k cs3
    return (.rep c ⟨a, b⟩ base, r)
  | _ + 1, _ => none

def parseTmpl (ctxs : Array Term) (s : String) : Option Tmpl := do
  let cs := s.toList
  let (t, []) ← parseTmplAux ctxs (cs.length + 1) cs | none
  return t

def parseLin (s : String) : Option Lin :=
  match s.splitOn ":" with | [as, bs] => do return ⟨← as.toNat?, ← bs.toNat?⟩ | _ => none

def parseOp (s : String) : Option Op :=
  match s.splitOn ":" with
  | ["b", ps] => do return .b (← parsePath ps)
  | ["h", ps] => do return .h (← parsePath ps)
  | ["u", ps] => do return .u (← parsePath ps)
  | ["f", ps, cs] => do return .f (← parsePath ps) (← cs.toNat?)
  | ["z", ps] => do return .z (← parsePath ps) none
  | ["z", ps, cs] => do return .z (← parsePath ps) (some (← cs.toNat?))
  | ["s", ps] => do return .s (← parsePath ps) none
  | ["s", ps, as, bs] => do return .s (← parsePath ps) (some ⟨← as.toNat?, ← bs.toNat?⟩)
  | ["m", ps, rs, as, bs] => do return .m (← parsePath ps) (← rs.toNat?) ⟨← as.toNat?, ← bs.toNat?⟩
  | ["c", ps, is] => do return .c (← parsePath ps) (← is.toNat?)
  | _ => none

def parseOps (s : String) : Option (List Op) := if s == "-" then some [] else (s.splitOn ",").mapM parseOp
def parseCtxs (s : String) : Option (Array Term) := do if s == "-" then return #[] else return (← (s.splitOn ",").mapM parseTermDyn).toArray

def parseRuleSpec (ctxs : Array Term) (s : String) : Option RuleSpec :=
  match s.splitOn "|" with
  | ["I1", ss, ars, ls, rs, bos, sos] => do
    guard (ss == "0" || ss == "1")
    return .ind1 (ss == "1") (← ars.toNat?) (← parseTmpl ctxs ls) (← parseTmpl ctxs rs) (← parseOps bos) (← parseOps sos)
  | ["I2", ss, ars, ls, rs, b0s, b1s, sos] => do
    guard (ss == "0" || ss == "1")
    return .ind2 (ss == "1") (← ars.toNat?) (← parseTmpl ctxs ls) (← parseTmpl ctxs rs) (← parseOps b0s) (← parseOps b1s) (← parseOps sos)
  | _ => none

def parseRuleSpecs (ctxs : Array Term) (s : String) : Option (List RuleSpec) :=
  if s == "-" then some [] else (s.splitOn ";").mapM (parseRuleSpec ctxs)

/-- Term-level entry point reusable directly by `BlcVerify.lean` for tag `BInd`. -/
def verifyIndTerm (t : Term) (args : List String) : Option (PLift (¬ HasNormalForm t)) :=
  match args with
  | [mode, preS, reqS, leftS, ctxsS, rulesS, stateS, n0S, stepS, mainOpsS, posS] => do
    guard (mode == "IH" || mode == "H" || mode == "IR" || mode == "R")
    let ctxs ← parseCtxs ctxsS
    verifyInd t (mode == "IH" || mode == "H") (← parseSteps preS) (← parsePath reqS) (← parsePath leftS)
      ctxs (← parseRuleSpecs ctxs rulesS) (← parseTmpl ctxs stateS)
      (← n0S.toNat?) (← parseLin stepS) (← parseOps mainOpsS) (← parsePath posS)
  | _ => none

/-- Verify `IH|IR <lid> <pre|-> <req> <left> <ctxs|-> <rules|-> <state> <n0> <sA:sB> <ops|-> <pos>`. -/
def checkLine (line : String) : Option {n : Nat // ∃ t, readLid n = some t ∧ ¬ HasNormalForm t} := do
  match line.trimAscii.toString.splitOn " " with
  | tag :: ns :: rest =>
    guard (tag == "IH" || tag == "IR")
    let n ← ns.toNat?
    match dec : readLid n with
    | none => none
    | some t => let ⟨h⟩ ← verifyIndTerm t (tag :: rest); return ⟨n, t, dec, h⟩
  | _ => none

-- Compile-time kernel checks
#guard (checkLine "IH 140067405 r,r,r000,r00,r0,r000,r000 r0 r lav0v1 I1|0|2|ar0:1:0:v0r0:1:0:v1|av0v1|z:r0,z:r1|u:r0,h:r,u:r0,h:r,c:r:0 aallaaav1v0lav0v1v1r0:1:0:lllaaav1v0lav0v1v1r0:1:0:v0 1 1:1 h:r0,h:r,m:r00:0:1:0,h:r00,f:r01:0,h:r0,h:r,s:r000:1:0,m:r00:0:1:0,u:r000,z:r00001,h:r00,h:r00,f:r01:0 r").isSome
#guard (checkLine "IH 168008265 r,r,r000,r000000,r00000,r00000000,r0000000,r000000,r00000,r0000,r0000 r r000 lav0v1 I1|0|2|ar0:1:0:v0r0:1:0:v1|av0v1|z:r0,z:r1|u:r0,h:r,u:r0,h:r,c:r:0 alaaaav0lv1lv0v0lav0v1r0:1:1:llaaaav0lv1lv0v0lav0v1 0 1:1 h:r,u:r0000,h:r000,h:r000,u:r000,h:r00,h:r00,s:r01:1:0,m:r0:0:1:0,h:r0,f:r1:0 r").isSome
#guard
  let ctxs : Array Term := #[lam (app (var 0) (var 1))]
  let okInd2 := match parseRuleSpecs ctxs "I2|0|2|ar0:1:0:v0r0:1:0:v1|av0v1|z:r0,z:r1|u:r0,z:r001,h:r,u:r0,z:r001,h:r|u:r0,h:r,u:r0,h:r,c:r:1" with
    | some specs => (verifyRules ctxs specs #[]).isSome | none => false
  let recTerm := app (lam (lam (app (var 1) (var 1)))) (lam (lam (app (var 1) (var 1))))
  let okIR := (verifyIndTerm recTerm ["IR", "-", "r", "r", "-", "-", "allav1v1llav1v1", "0", "1:0", "b:r", "r0"]).isSome
  okInd2 && okIR
#guard (checkLine "IH 0 - r r - - v0 0 1:0 - r").isNone
#guard (checkLine "IH 21185 - r r - - av0v0 0 1:0 - r").isNone
#guard (checkLine "IR 21185 - r r - - lv0 0 1:0 - r0").isNone

def audit (stream : IO.FS.Stream) (expected : Nat) : IO Unit := do
  let mut seen : Std.HashMap Nat Unit := {}
  let mut count := 0
  repeat
    let line ← stream.getLine
    if line.isEmpty then break
    if line.trimAscii.isEmpty then continue
    count := count + 1
    let some ⟨lid, _⟩ := checkLine line | throw (IO.userError s!"Inductive scheme rejected at line {count}")
    if seen.contains lid then throw (IO.userError s!"Duplicate inductive scheme LID {lid} at line {count}")
    unless count ≤ expected do throw (IO.userError s!"Inductive scheme count exceeded {expected} at line {count}")
    seen := seen.insert lid ()
  unless count == expected do throw (IO.userError s!"Expected {expected} inductive schemes, read {count}")
  IO.println s!"Verified {count} inductive divergence schemes"

end Limb.Theory.IndSchemes
