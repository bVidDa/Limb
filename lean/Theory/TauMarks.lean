import Theory.LambdaI
import Theory.Schemes
import Theory.DecoratedChurch

/-!
Explicit-`MTerm` Tau-Marks Calculus & Composition-Word Cut-Loop Verifier (`BTM`).
Every `MTerm.tau` node is placed ONCE at seed (erasure = seed) and never invented during reduction.
Proves `mterm_sn`, `mstep_local_confluence`, `mterm_unique_nf`, `HasMNF` monotonicity + `DropOne`
strict drop, and `verifyBlcTauMarks_sound` (`BTM C` composition-word cut-loop).
-/
namespace Limb.Theory.TauMarks
open Limb.Trap Limb.Trap.Term Limb.Theory.LambdaI
open Limb.Theory.DecoratedChurch (parseBlc)
open Limb.Theory.Schemes (inScope parseSteps)

-- 1. Explicit-`tau` AST, parallel renaming/substitution, erasure, and mark counting
inductive MTerm where | var (i : Nat) | lam (b : MTerm) | app (f a : MTerm) | tau (m : MTerm) deriving DecidableEq
def ofTerm : Term → MTerm | .var i => .var i | .lam b => .lam (ofTerm b) | .app f a => .app (ofTerm f) (ofTerm a)
def erase : MTerm → Term | .var i => .var i | .lam b => .lam (erase b) | .app f a => .app (erase f) (erase a) | .tau m => erase m
theorem erase_ofTerm (t : Term) : erase (ofTerm t) = t := by induction t with | var _ => rfl | lam _ ih => exact congrArg Term.lam ih | app _ _ il ir => exact app_eq il ir
def liftRen (ρ : Nat → Nat) : Nat → Nat | 0 => 0 | i + 1 => ρ i + 1
def mRen (ρ : Nat → Nat) : MTerm → MTerm | .var i => .var (ρ i) | .lam b => .lam (mRen (liftRen ρ) b) | .app f a => .app (mRen ρ f) (mRen ρ a) | .tau m => .tau (mRen ρ m)
def upSub (σ : Nat → MTerm) : Nat → MTerm | 0 => .var 0 | i + 1 => mRen Nat.succ (σ i)
def mSub (σ : Nat → MTerm) : MTerm → MTerm | .var i => σ i | .lam b => .lam (mSub (upSub σ) b) | .app f a => .app (mSub σ f) (mSub σ a) | .tau m => .tau (mSub σ m)
def substEnv (k : Nat) (u : MTerm) (i : Nat) : MTerm := if i < k then .var i else if i = k then u else .var (i - 1)
abbrev mLift0 (m : MTerm) : MTerm := mRen Nat.succ m
abbrev mSubst (k : Nat) (u m : MTerm) : MTerm := mSub (substEnv k u) m
def mCount : MTerm → Nat | .var _ => 0 | .lam b => mCount b | .app f a => mCount f + mCount a | .tau m => mCount m + 1
def mUses (i : Nat) : MTerm → Nat | .var j => if i = j then 1 else 0 | .lam b => mUses (i + 1) b | .app f a => mUses i f + mUses i a | .tau m => mUses i m
def tauScore : MTerm → Nat | .var _ => 0 | .lam b => tauScore b | .tau m => tauScore m | .app f a => tauScore f + tauScore a + mCount f
def mIsLambdaI (m : MTerm) : Prop := isLambdaI (erase m) = true

theorem mRen_ext {ρ σ : Nat → Nat} (h : ∀ i, ρ i = σ i) (m : MTerm) : mRen ρ m = mRen σ m := by induction m generalizing ρ σ with | var i => exact congrArg MTerm.var (h i) | lam _ ih => exact congrArg MTerm.lam (ih fun i => by cases i <;> simp [liftRen, h]) | app _ _ il ir => simp [mRen, il h, ir h] | tau _ ih => exact congrArg MTerm.tau (ih h)
theorem mRen_comp (ρ σ : Nat → Nat) (m : MTerm) : mRen ρ (mRen σ m) = mRen (fun i => ρ (σ i)) m := by induction m generalizing ρ σ with | var _ => rfl | lam _ ih => simp [mRen, ih]; exact mRen_ext (fun i => by cases i <;> rfl) _ | app _ _ il ir => simp [mRen, il ρ σ, ir ρ σ] | tau _ ih => exact congrArg MTerm.tau (ih ρ σ)
theorem mSub_ext {σ τ : Nat → MTerm} (h : ∀ i, σ i = τ i) (m : MTerm) : mSub σ m = mSub τ m := by induction m generalizing σ τ with | var i => exact h i | lam _ ih => exact congrArg MTerm.lam (ih fun i => by cases i <;> simp [upSub, h]) | app _ _ il ir => simp [mSub, il h, ir h] | tau _ ih => exact congrArg MTerm.tau (ih h)
theorem mSub_id (m : MTerm) : mSub MTerm.var m = m := by induction m with | var _ => rfl | lam _ ih => simp only [mSub]; rw [mSub_ext (fun i => by cases i <;> rfl : ∀ i, upSub MTerm.var i = MTerm.var i), ih] | app _ _ il ir => simp [mSub, il, ir] | tau _ ih => exact congrArg MTerm.tau ih
theorem mRen_eq_mSub (ρ : Nat → Nat) (m : MTerm) : mRen ρ m = mSub (fun i => .var (ρ i)) m := by induction m generalizing ρ with | var _ => rfl | lam _ ih => simp [mRen, mSub, ih]; exact mSub_ext (fun i => by cases i <;> rfl) _ | app _ _ il ir => simp [mRen, mSub, il ρ, ir ρ] | tau _ ih => exact congrArg MTerm.tau (ih ρ)
theorem mRen_mSub (ρ : Nat → Nat) (σ : Nat → MTerm) (m : MTerm) : mRen ρ (mSub σ m) = mSub (fun i => mRen ρ (σ i)) m := by induction m generalizing ρ σ with | var _ => rfl | lam _ ih => simp only [mSub, mRen, ih]; exact congrArg MTerm.lam (mSub_ext (fun i => by cases i with | zero => rfl | succ j => simp [upSub, mRen_comp, liftRen]) _) | app _ _ il ir => simp [mSub, mRen, il ρ σ, ir ρ σ] | tau _ ih => exact congrArg MTerm.tau (ih ρ σ)
theorem mSub_mRen (σ : Nat → MTerm) (ρ : Nat → Nat) (m : MTerm) : mSub σ (mRen ρ m) = mSub (fun i => σ (ρ i)) m := by induction m generalizing σ ρ with | var _ => rfl | lam _ ih => simp only [mSub, mRen, ih]; exact congrArg MTerm.lam (mSub_ext (fun i => by cases i <;> rfl) _) | app _ _ il ir => simp [mSub, mRen, il σ ρ, ir σ ρ] | tau _ ih => exact congrArg MTerm.tau (ih σ ρ)
theorem mSub_comp (σ τ : Nat → MTerm) (m : MTerm) : mSub σ (mSub τ m) = mSub (fun i => mSub σ (τ i)) m := by induction m generalizing σ τ with | var _ => rfl | lam _ ih => simp only [mSub, ih]; exact congrArg MTerm.lam (mSub_ext (fun i => by cases i with | zero => rfl | succ j => simp [upSub, mSub_mRen, mRen_mSub]) _) | app _ _ il ir => simp [mSub, il σ τ, ir σ τ] | tau _ ih => exact congrArg MTerm.tau (ih σ τ)
theorem upSub_substEnv (k : Nat) (u : MTerm) (i : Nat) : upSub (substEnv k u) i = substEnv (k + 1) (mLift0 u) i := by cases i with | zero => simp [upSub, substEnv] | succ j => simp only [upSub, substEnv]; by_cases h1 : j < k; simp [h1, show j + 1 < k + 1 by omega, mRen]; by_cases h2 : j = k; subst h2; simp [h1]; simp [h1, h2, show ¬(j + 1 < k + 1) by omega, mRen]; omega
theorem mSub_subst0 (σ : Nat → MTerm) (u m : MTerm) : mSub σ (mSubst 0 u m) = mSubst 0 (mSub σ u) (mSub (upSub σ) m) := by simp only [mSubst, mSub_comp]; refine mSub_ext (fun i => ?_) m; cases i with | zero => rfl | succ j => simp only [substEnv, upSub, mSub_mRen, Nat.not_lt_zero, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, mSub]; exact ((mSub_ext (fun _ => rfl) (σ j)).trans (mSub_id (σ j))).symm
theorem mRen_subst0 (ρ : Nat → Nat) (u m : MTerm) : mRen ρ (mSubst 0 u m) = mSubst 0 (mRen ρ u) (mRen (liftRen ρ) m) := by simp only [mSubst, mRen_mSub, mSub_mRen]; exact mSub_ext (fun i => by cases i <;> simp [substEnv, liftRen, mRen]) m
theorem mSubst_mLift0 (u m : MTerm) : mSubst 0 u (mLift0 m) = m := by simp only [mSubst, mLift0, mSub_mRen]; exact (mSub_ext (fun _ => rfl) m).trans (mSub_id m)
theorem liftRen_bump (c i : Nat) : liftRen (Limb.Trap.bump c) i = Limb.Trap.bump (c + 1) i := by cases i with | zero => simp [liftRen, Limb.Trap.bump] | succ j => simp [liftRen, Limb.Trap.bump_succ]
theorem erase_mRen_bump (c : Nat) (m : MTerm) : erase (mRen (Limb.Trap.bump c) m) = lift c (erase m) := by induction m generalizing c with | var _ => rfl | lam _ ih => simp only [mRen, erase, lift]; rw [mRen_ext (liftRen_bump c), ih (c + 1)] | app _ _ il ir => exact app_eq (il c) (ir c) | tau _ ih => exact ih c
theorem erase_mLift0 (m : MTerm) : erase (mLift0 m) = lift 0 (erase m) := by change erase (mRen Nat.succ m) = _; rw [mRen_ext (fun _ => by simp [Limb.Trap.bump] : ∀ i, Nat.succ i = Limb.Trap.bump 0 i), erase_mRen_bump]
theorem erase_mSubst (k : Nat) (u m : MTerm) : erase (mSubst k u m) = subst k (erase u) (erase m) := by induction m generalizing k u with | var i => simp only [mSubst, mSub, substEnv, erase, subst]; by_cases h1 : i < k; simp [h1, erase]; by_cases h2 : i = k; subst h2; simp [h1]; simp [h1, h2, erase] | lam b ih => simp only [mSubst, mSub, erase, subst]; rw [mSub_ext (upSub_substEnv k u) b, ih (k + 1) (mLift0 u), erase_mLift0] | app _ _ il ir => exact app_eq (il k u) (ir k u) | tau _ ih => exact ih k u
theorem mLift0_ofTerm (t : Term) : mLift0 (ofTerm t) = ofTerm (lift 0 t) := by
  have aux : ∀ c t, mRen (Limb.Trap.bump c) (ofTerm t) = ofTerm (lift c t) := fun c t => by induction t generalizing c with | var _ => rfl | lam _ ih => simp only [ofTerm, mRen, lift]; rw [mRen_ext (liftRen_bump c), ih (c + 1)] | app _ _ il ir => simp [ofTerm, mRen, lift, il c, ir c]
  change mRen Nat.succ (ofTerm t) = _; rw [mRen_ext (fun _ => by simp [Limb.Trap.bump] : ∀ i, Nat.succ i = Limb.Trap.bump 0 i), aux 0 t]
theorem mSubst_ofTerm (k : Nat) (u t : Term) : mSubst k (ofTerm u) (ofTerm t) = ofTerm (subst k u t) := by induction t generalizing k u with | var i => simp only [ofTerm, mSubst, mSub, substEnv, subst]; by_cases h1 : i < k; simp [h1, ofTerm]; by_cases h2 : i = k; subst h2; simp [h1]; simp [h1, h2, ofTerm] | lam b ih => exact congrArg MTerm.lam (by rw [mSub_ext (upSub_substEnv k (ofTerm u)), mLift0_ofTerm]; exact ih (k + 1) (lift 0 u)) | app _ _ il ir => simp [ofTerm, mSubst, mSub, subst, il k u, ir k u]
theorem mUses_eq (i : Nat) (m : MTerm) : mUses i m = Limb.Height.uses i (erase m) := by induction m generalizing i with | var _ => rfl | lam _ ih => exact ih (i + 1) | app _ _ il ir => simp [mUses, erase, Limb.Height.uses, il i, ir i] | tau _ ih => exact ih i
theorem mCount_mRen (ρ : Nat → Nat) (m : MTerm) : mCount (mRen ρ m) = mCount m := by induction m generalizing ρ with | var _ => rfl | lam _ ih => exact ih (liftRen ρ) | app _ _ il ir => simp [mCount, mRen, il ρ, ir ρ] | tau _ ih => simp [mCount, mRen, ih ρ]
theorem mCount_mSubst (k : Nat) (u m : MTerm) : mCount (mSubst k u m) = mCount m + mUses k m * mCount u := by induction m generalizing k u with | var i => simp only [mSubst, mSub, substEnv, mCount, mUses]; by_cases h1 : i < k; simp [h1, show k ≠ i by omega, mCount]; by_cases h2 : i = k; subst h2; simp [h1]; simp [h1, h2, show k ≠ i by omega, mCount] | lam b ih => simp only [mSubst, mSub, mCount, mUses]; rw [mSub_ext (upSub_substEnv k u) b, ih (k + 1) (mLift0 u), mCount_mRen] | app _ _ il ir => simp [mSubst, mSub, mCount, mUses, il k u, ir k u, Nat.add_mul]; omega | tau _ ih => simp [mSubst, mSub, mCount, mUses, ih k u]; omega
theorem mCount_le_mSub (σ : Nat → MTerm) (m : MTerm) : mCount m ≤ mCount (mSub σ m) := by induction m generalizing σ with | var _ => simp [mCount] | lam _ ih => exact ih (upSub σ) | app _ _ il ir => simp [mCount, mSub]; have := il σ; have := ir σ; omega | tau _ ih => simp [mCount, mSub]; exact ih σ
theorem uses_mRen_eq (m : MTerm) (ρ : Nat → Nat) (k : Nat) (hk : ∀ j, ρ j = k ↔ j = k) : Limb.Height.uses k (erase (mRen ρ m)) = Limb.Height.uses k (erase m) := by induction m generalizing ρ k with | var j => simp [mRen, erase, Limb.Height.uses]; by_cases h1 : k = j; subst h1; simp [(hk k).mpr rfl]; simp [h1, show k ≠ ρ j from fun e => h1 ((hk j).mp e.symm).symm] | lam _ ih => exact ih (liftRen ρ) (k + 1) (fun j => by cases j with | zero => simp [liftRen] | succ j => simp [liftRen, hk j]) | app _ _ il ir => simp [mRen, erase, Limb.Height.uses, il ρ k hk, ir ρ k hk] | tau _ ih => exact ih ρ k hk
theorem mIsLambdaI_mRen (ρ : Nat → Nat) (h : mIsLambdaI m) : mIsLambdaI (mRen ρ m) := by induction m generalizing ρ with | var _ => rfl | tau _ ih => exact ih ρ h | lam b ih => simp only [mIsLambdaI, erase, mRen, isLambdaI, Bool.and_eq_true, decide_eq_true_eq] at h ⊢; exact ⟨by rw [uses_mRen_eq b (liftRen ρ) 0 (fun j => by cases j <;> simp [liftRen])]; exact h.1, ih (liftRen ρ) h.2⟩ | app _ _ il ir => simp only [mIsLambdaI, erase, mRen, isLambdaI, Bool.and_eq_true] at h ⊢; exact ⟨il ρ h.1, ir ρ h.2⟩
theorem mIsLambdaI_mSub {σ : Nat → MTerm} (hσ : ∀ i, mIsLambdaI (σ i)) (hm : mIsLambdaI m) : mIsLambdaI (mSub σ m) := by
  induction m generalizing σ with
  | var i => exact hσ i | tau _ ih => exact ih hσ hm
  | app _ _ il ir => simp only [mIsLambdaI, erase, mSub, isLambdaI, Bool.and_eq_true] at hm ⊢; exact ⟨il hσ hm.1, ir hσ hm.2⟩
  | lam b ih =>
    have hu : ∀ (x : MTerm) (τ : Nat → MTerm) (k : Nat), τ k = .var k → (∀ j, j ≠ k → Limb.Height.uses k (erase (τ j)) = 0) → Limb.Height.uses k (erase x) ≤ Limb.Height.uses k (erase (mSub τ x)) := fun x => by
      induction x with | var j => intro τ k hk _; simp only [mSub, erase, Limb.Height.uses]; split; rename_i e; subst e; rw [hk]; simp [erase, Limb.Height.uses]; omega | lam _ ihx => intro τ k hk hne; refine ihx (upSub τ) (k + 1) (by simp [upSub, hk, mRen]) (fun j hj => by cases j with | zero => simp [upSub, erase, Limb.Height.uses] | succ r => simp only [upSub]; rw [erase_mLift0, Limb.Height.uses_lift_hi _ (Nat.zero_le k)]; exact hne r (by omega)) | app _ _ il ir => intro τ k hk hne; simp only [mSub, erase, Limb.Height.uses]; have := il τ k hk hne; have := ir τ k hk hne; omega | tau _ ihx => exact ihx
    simp only [mIsLambdaI, erase, mSub, isLambdaI, Bool.and_eq_true, decide_eq_true_eq] at hm ⊢
    exact ⟨Nat.lt_of_lt_of_le hm.1 (hu b (upSub σ) 0 rfl (fun j hj => by cases j with | zero => omega | succ r => simp only [upSub]; rw [erase_mLift0, Limb.Height.uses_lift_lo _ (Nat.zero_le 0)]; simp)), ih (fun i => by cases i with | zero => rfl | succ r => exact mIsLambdaI_mRen Nat.succ (hσ r)) hm.2⟩

-- 2. `MStep` reduction, strong normalization, local confluence, unique NF
inductive MStep : MTerm → MTerm → Prop where
  | beta : MStep (.app (.lam b) a) (mSubst 0 a b) | tauApp : MStep (.app (.tau f) a) (.tau (.app f a))
  | lam : MStep b b' → MStep (.lam b) (.lam b') | appL : MStep f f' → MStep (.app f a) (.app f' a)
  | appR : MStep a a' → MStep (.app f a) (.app f a') | tau : MStep m m' → MStep (.tau m) (.tau m')
inductive MSteps : MTerm → MTerm → Prop where | refl : MSteps m m | next : MStep m u → MSteps u v → MSteps m v
theorem MSteps.trans (p : MSteps a b) (q : MSteps b c) : MSteps a c := by induction p with | refl => exact q | next s _ ih => exact .next s (ih q)
theorem MSteps.lam (p : MSteps b b') : MSteps (.lam b) (.lam b') := by induction p with | refl => exact .refl | next s _ ih => exact .next (.lam s) ih
theorem MSteps.appL (p : MSteps f f') : MSteps (.app f a) (.app f' a) := by induction p with | refl => exact .refl | next s _ ih => exact .next (.appL s) ih
theorem MSteps.appR (p : MSteps a a') : MSteps (.app f a) (.app f a') := by induction p with | refl => exact .refl | next s _ ih => exact .next (.appR s) ih
theorem MSteps.tau (p : MSteps m m') : MSteps (.tau m) (.tau m') := by induction p with | refl => exact .refl | next s _ ih => exact .next (.tau s) ih
theorem msteps_ofTerm (p : Steps t u) : MSteps (ofTerm t) (ofTerm u) := by
  have bs : ∀ {x y}, Beta x y → MStep (ofTerm x) (ofTerm y) := fun h => by induction h with | root => rw [← mSubst_ofTerm]; exact .beta | body _ ih => exact .lam ih | left _ ih => exact .appL ih | right _ ih => exact .appR ih
  induction p with | refl => exact .refl | next s _ ih => exact .next (bs s) ih
def MNormal (m : MTerm) : Prop := ¬ ∃ u, MStep m u
def MSN (m : MTerm) : Prop := Acc (fun y x => MStep x y) m
theorem mstep_erase_or_score (h : MStep m m') : Beta (erase m) (erase m') ∨ (erase m' = erase m ∧ mCount m' = mCount m ∧ tauScore m' < tauScore m) := by
  induction h with
  | beta => left; simp only [erase, erase_mSubst]; exact .root | tauApp => right; simp [erase, mCount, tauScore]; omega
  | lam _ ih => rcases ih with h | ⟨he, hc, hs⟩; exact .inl (.body h); exact .inr ⟨by simp [erase, he], hc, hs⟩
  | appL _ ih => rcases ih with h | ⟨he, hc, hs⟩; exact .inl (.left h); exact .inr ⟨by simp [erase, he], by simp [mCount, hc], by simp [tauScore, hc]; omega⟩
  | appR _ ih => rcases ih with h | ⟨he, hc, hs⟩; exact .inl (.right h); exact .inr ⟨by simp [erase, he], by simp [mCount, hc], by simp [tauScore]; omega⟩
  | tau _ ih => rcases ih with h | ⟨he, hc, hs⟩; exact .inl h; exact .inr ⟨he, by simp [mCount, hc], hs⟩
theorem mterm_sn (h : SN (erase m)) : MSN m := by
  have aux : ∀ t, SN t → ∀ k m, erase m = t → tauScore m = k → MSN m := fun t ht => by
    induction ht with | intro t _ iht => intro k; induction k using Nat.strongRecOn with | ind k ihk => intro m he hk; refine Acc.intro m fun m' hs => ?_; rcases mstep_erase_or_score hs with hb | ⟨he', _, hsc⟩; exact iht (erase m') (he ▸ hb) (tauScore m') m' rfl rfl; exact ihk (tauScore m') (hk ▸ hsc) m' (he'.trans he) rfl
  exact aux (erase m) h (tauScore m) m rfl rfl
theorem mnormal_erase (h : MNormal v) : Normal (erase v) := by
  induction v with
  | var _ => rintro ⟨_, s⟩; cases s | lam _ ih => rintro ⟨_, s⟩; (cases s with | body q => exact ih (fun ⟨u, hu⟩ => h ⟨.lam u, .lam hu⟩) ⟨_, q⟩) | tau _ ih => exact ih (fun ⟨u, hu⟩ => h ⟨.tau u, .tau hu⟩)
  | app f a il ir =>
    rintro ⟨_, s⟩; generalize he : erase (.app f a) = e at s
    cases s with
    | root => (cases f with | lam _ => exact h ⟨_, .beta⟩ | tau _ => exact h ⟨_, .tauApp⟩ | var _ | app _ _ => cases he)
    | body _ => cases he | left q => cases he; exact il (fun ⟨u, hu⟩ => h ⟨.app u a, .appL hu⟩) ⟨_, q⟩ | right q => cases he; exact ir (fun ⟨u, hu⟩ => h ⟨.app f u, .appR hu⟩) ⟨_, q⟩
theorem msteps_erase (p : MSteps m v) : Steps (erase m) (erase v) := by induction p with | refl => exact .refl | next s _ ih => rcases mstep_erase_or_score s with hb | ⟨he, _, _⟩; exact .next hb ih; exact he ▸ ih
theorem mIsLambdaI_mstep (hli : mIsLambdaI m) (h : MStep m m') : mIsLambdaI m' := by rcases mstep_erase_or_score h with hb | ⟨he, _, _⟩; exact isLambdaI_beta hli hb; unfold mIsLambdaI; rw [he]; exact hli
theorem mIsLambdaI_msteps (hli : mIsLambdaI m) (p : MSteps m m') : mIsLambdaI m' := by induction p with | refl => exact hli | next s _ ih => exact ih (mIsLambdaI_mstep hli s)
theorem mCount_le_mstep (hli : mIsLambdaI m) (h : MStep m m') : mCount m ≤ mCount m' := by
  induction h with
  | @beta b a => simp only [mIsLambdaI, erase, isLambdaI, Bool.and_eq_true, decide_eq_true_eq] at hli; have hpos : 0 < mUses 0 b := (by rw [mUses_eq]; exact hli.1.1); rw [mCount_mSubst]; simp only [mCount]; have := Nat.le_mul_of_pos_left (mCount a) hpos; omega
  | tauApp => simp [mCount]; omega | lam _ ih => simp only [mIsLambdaI, erase, isLambdaI, Bool.and_eq_true] at hli; exact ih hli.2
  | appL _ ih => simp only [mIsLambdaI, erase, isLambdaI, Bool.and_eq_true] at hli; simp [mCount]; have := ih hli.1; omega
  | appR _ ih => simp only [mIsLambdaI, erase, isLambdaI, Bool.and_eq_true] at hli; simp [mCount]; have := ih hli.2; omega | tau _ ih => simp [mCount]; exact ih hli
theorem mCount_le_msteps (hli : mIsLambdaI m) (p : MSteps m m') : mCount m ≤ mCount m' := by induction p with | refl => exact Nat.le_refl _ | next s _ ih => exact Nat.le_trans (mCount_le_mstep hli s) (ih (mIsLambdaI_mstep hli s))
theorem mstep_mRen (ρ : Nat → Nat) (h : MStep m m') : MStep (mRen ρ m) (mRen ρ m') := by induction h generalizing ρ with | beta => rw [mRen_subst0]; exact .beta | tauApp => exact .tauApp | lam _ ih => exact .lam (ih (liftRen ρ)) | appL _ ih => exact .appL (ih ρ) | appR _ ih => exact .appR (ih ρ) | tau _ ih => exact .tau (ih ρ)
theorem msteps_mRen (ρ : Nat → Nat) (p : MSteps m m') : MSteps (mRen ρ m) (mRen ρ m') := by induction p with | refl => exact .refl | next s _ ih => exact .next (mstep_mRen ρ s) ih
theorem mstep_mSub (σ : Nat → MTerm) (h : MStep m m') : MStep (mSub σ m) (mSub σ m') := by induction h generalizing σ with | beta => rw [mSub_subst0]; exact .beta | tauApp => exact .tauApp | lam _ ih => exact .lam (ih (upSub σ)) | appL _ ih => exact .appL (ih σ) | appR _ ih => exact .appR (ih σ) | tau _ ih => exact .tau (ih σ)
theorem msteps_mSub (σ : Nat → MTerm) (p : MSteps m m') : MSteps (mSub σ m) (mSub σ m') := by induction p with | refl => exact .refl | next s _ ih => exact .next (mstep_mSub σ s) ih
theorem msteps_mSub_env {σ τ : Nat → MTerm} (h : ∀ i, MSteps (σ i) (τ i)) (m : MTerm) : MSteps (mSub σ m) (mSub τ m) := by induction m generalizing σ τ with | var i => exact h i | lam _ ih => exact .lam (ih fun i => by cases i with | zero => exact .refl | succ j => exact msteps_mRen Nat.succ (h j)) | app _ _ il ir => exact (MSteps.appL (il h)).trans (MSteps.appR (ir h)) | tau _ ih => exact .tau (ih h)
theorem msteps_mSubst_arg (k : Nat) (m : MTerm) (h : MStep u u') : MSteps (mSubst k u m) (mSubst k u' m) := msteps_mSub_env (fun i => by simp only [substEnv]; split; exact .refl; split; exact .next h .refl; exact .refl) m
theorem mstep_local_confluence {m u v : MTerm} (h1 : MStep m u) (h2 : MStep m v) : ∃ w, MSteps u w ∧ MSteps v w := by
  induction h1 generalizing v with
  | beta => cases h2 with | beta => exact ⟨_, .refl, .refl⟩ | appL hl => (cases hl with | lam hb => exact ⟨_, .next (mstep_mSub _ hb) .refl, .next .beta .refl⟩) | appR hr => exact ⟨_, msteps_mSubst_arg 0 _ hr, .next .beta .refl⟩
  | tauApp => cases h2 with | tauApp => exact ⟨_, .refl, .refl⟩ | appL hl => (cases hl with | tau ht => exact ⟨_, .next (.tau (.appL ht)) .refl, .next .tauApp .refl⟩) | appR hr => exact ⟨_, .next (.tau (.appR hr)) .refl, .next .tauApp .refl⟩
  | lam _ ih => cases h2 with | lam h2 => obtain ⟨w, p, q⟩ := ih h2; exact ⟨.lam w, p.lam, q.lam⟩
  | tau _ ih => cases h2 with | tau h2 => obtain ⟨w, p, q⟩ := ih h2; exact ⟨.tau w, p.tau, q.tau⟩
  | appL hl ih => cases h2 with | beta => (cases hl with | lam hb => exact ⟨_, .next .beta .refl, .next (mstep_mSub _ hb) .refl⟩) | tauApp => (cases hl with | tau ht => exact ⟨_, .next .tauApp .refl, .next (.tau (.appL ht)) .refl⟩) | appL hr => obtain ⟨w, p, q⟩ := ih hr; exact ⟨.app w _, p.appL, q.appL⟩ | appR hr => exact ⟨.app _ _, .next (.appR hr) .refl, .next (.appL hl) .refl⟩
  | appR hr ih => cases h2 with | beta => exact ⟨_, .next .beta .refl, msteps_mSubst_arg 0 _ hr⟩ | tauApp => exact ⟨_, .next .tauApp .refl, .next (.tau (.appR hr)) .refl⟩ | appL hl => exact ⟨.app _ _, .next (.appL hl) .refl, .next (.appR hr) .refl⟩ | appR hr2 => obtain ⟨w, p, q⟩ := ih hr2; exact ⟨.app _ w, p.appR, q.appR⟩
theorem newman {m u v : MTerm} (hsn : MSN m) (h1 : MSteps m u) (h2 : MSteps m v) : ∃ w, MSteps u w ∧ MSteps v w := by induction hsn generalizing u v with | intro _ _ ih => cases h1 with | refl => exact ⟨v, h2, .refl⟩ | next s1 r1 => cases h2 with | refl => exact ⟨u, .refl, .next s1 r1⟩ | next s2 r2 => obtain ⟨_, p1, p2⟩ := mstep_local_confluence s1 s2; obtain ⟨_, q1, q2⟩ := ih _ s1 r1 p1; obtain ⟨z2, t1, t2⟩ := ih _ s2 (p2.trans q2) r2; exact ⟨z2, q1.trans t1, t2⟩
theorem mterm_unique_nf {m u v : MTerm} (hsn : MSN m) (h1 : MSteps m u) (nu : MNormal u) (h2 : MSteps m v) (nv : MNormal v) : u = v := by
  have eq_nf : ∀ {a b}, MNormal a → MSteps a b → a = b := fun hn p => by cases p with | refl => rfl | next s _ => exact False.elim (hn ⟨_, s⟩)
  obtain ⟨_, p, q⟩ := newman hsn h1 h2; rw [eq_nf nu p, eq_nf nv q]

-- 3. `HasMNF` monotonicity, `DropLe`/`DropOne` strict drop, `Sim`, `Down`, `Cut0`
def HasMNF (m : MTerm) (n : Nat) : Prop := ∃ v, MSteps m v ∧ MNormal v ∧ mCount v = n
theorem HasMNF.msn (hli : mIsLambdaI m) (h : HasMNF m n) : MSN m := by obtain ⟨v, hp, hnv, _⟩ := h; exact mterm_sn (lambdaI_sn hli ⟨erase v, msteps_erase hp, mnormal_erase hnv⟩)
theorem MSN.exists_nf (hsn : MSN m) : ∃ v, MSteps m v ∧ MNormal v := by induction hsn with | intro x _ ih => by_cases h : ∃ u, MStep x u; obtain ⟨u, hu⟩ := h; obtain ⟨v, hp, hnv⟩ := ih u hu; exact ⟨v, .next hu hp, hnv⟩; exact ⟨x, .refl, h⟩
theorem MSN.of_msteps (hsn : MSN a) (p : MSteps a b) : MSN b := by induction p with | refl => exact hsn | next s _ ih => exact ih (Acc.inv hsn s)
theorem HasMNF.unique (hli : mIsLambdaI m) (h1 : HasMNF m n1) (h2 : HasMNF m n2) : n1 = n2 := by obtain ⟨v1, p1, nv1, c1⟩ := h1; obtain ⟨v2, p2, nv2, c2⟩ := h2; rw [← c1, ← c2, mterm_unique_nf (HasMNF.msn hli ⟨v1, p1, nv1, c1⟩) p1 nv1 p2 nv2]
theorem HasMNF.step_fwd (hli : mIsLambdaI m) (h : MStep m m') (hn : HasMNF m n) : HasMNF m' n := by have hsn := hn.msn hli; obtain ⟨v, hp, hnv⟩ := MSN.exists_nf (Acc.inv hsn h); obtain ⟨v0, hp0, hnv0, hc0⟩ := hn; exact ⟨v, hp, hnv, (mterm_unique_nf hsn (.next h hp) hnv hp0 hnv0) ▸ hc0⟩
theorem HasMNF.step_bwd (h : MStep m m') (hn : HasMNF m' n) : HasMNF m n := by obtain ⟨v, hp, hnv, hc⟩ := hn; exact ⟨v, .next h hp, hnv, hc⟩
inductive MSubterm : MTerm → MTerm → Prop where | here : MSubterm m m | lam : MSubterm s b → MSubterm s (.lam b) | appL : MSubterm s f → MSubterm s (.app f a) | appR : MSubterm s a → MSubterm s (.app f a) | tau : MSubterm s m → MSubterm s (.tau m)
theorem MSubterm.mstep_lift (sub : MSubterm s m) (h : MStep s s') : ∃ m', MStep m m' ∧ MSubterm s' m' := by induction sub with | here => exact ⟨s', h, .here⟩ | lam _ ih => obtain ⟨_, hs, hb⟩ := ih; exact ⟨_, .lam hs, .lam hb⟩ | appL _ ih => obtain ⟨_, hs, hb⟩ := ih; exact ⟨_, .appL hs, .appL hb⟩ | appR _ ih => obtain ⟨_, hs, hb⟩ := ih; exact ⟨_, .appR hs, .appR hb⟩ | tau _ ih => obtain ⟨_, hs, hb⟩ := ih; exact ⟨_, .tau hs, .tau hb⟩
theorem MSubterm.msteps_lift (sub : MSubterm s m) (p : MSteps s s') : ∃ m', MSteps m m' ∧ MSubterm s' m' := by induction p generalizing m with | refl => exact ⟨m, .refl, sub⟩ | next st _ ih => obtain ⟨_, hs1, sub1⟩ := sub.mstep_lift st; obtain ⟨_, hs2, sub2⟩ := ih sub1; exact ⟨_, .next hs1 hs2, sub2⟩
theorem MSubterm.mCount_le (sub : MSubterm s m) : mCount s ≤ mCount m := by induction sub with | here => exact Nat.le_refl _ | lam _ ih => exact ih | appL _ ih => simp [mCount]; omega | appR _ ih => simp [mCount]; omega | tau _ ih => simp [mCount]; omega
theorem HasMNF.subterm (hli : mIsLambdaI m) (sub : MSubterm s m) (hn : HasMNF m n) : ∃ k, k ≤ n ∧ HasMNF s k := by
  have hsn := hn.msn hli
  have hsn_s : MSN s := (show ∀ x, MSN x → ∀ y, MSubterm y x → MSN y from fun x hx => by induction hx with | intro _ _ ih => intro y hy; exact Acc.intro y fun y' hy' => by obtain ⟨x', hx', hy''⟩ := hy.mstep_lift hy'; exact ih x' hx' y' hy'') m hsn s sub
  obtain ⟨vs, ps, nvs⟩ := hsn_s.exists_nf; obtain ⟨m', pm', sub'⟩ := sub.msteps_lift ps; obtain ⟨vm, pvm, nvm, cvm⟩ := hn; obtain ⟨vm2, pvm2, nvm2⟩ := (hsn.of_msteps pm').exists_nf
  exact ⟨mCount vs, by rw [← cvm, ← mterm_unique_nf hsn (pm'.trans pvm2) nvm2 pvm nvm]; exact Nat.le_trans sub'.mCount_le (mCount_le_msteps (mIsLambdaI_msteps hli pm') pvm2), vs, ps, nvs, rfl⟩
theorem HasMNF.sub_cut (hli : mIsLambdaI (mSub σ c)) (hn : HasMNF (mSub σ c) n) : ∃ k, k ≤ n ∧ HasMNF c k := by
  have hsn := hn.msn hli
  have hsn_c : MSN c := (show ∀ x, MSN x → ∀ y, x = mSub σ y → MSN y from fun x hx => by induction hx with | intro _ _ ih => intro y hy; subst hy; exact Acc.intro y fun y' hy' => ih _ (mstep_mSub σ hy') y' rfl) _ hsn c rfl
  obtain ⟨vc, pvc, nvc⟩ := hsn_c.exists_nf; have pm := msteps_mSub σ pvc; obtain ⟨vm, pvm, nvm, cvm⟩ := hn; obtain ⟨vm2, pvm2, nvm2⟩ := (hsn.of_msteps pm).exists_nf
  exact ⟨mCount vc, by rw [← cvm, ← mterm_unique_nf hsn (pm.trans pvm2) nvm2 pvm nvm]; exact Nat.le_trans (mCount_le_mSub σ vc) (mCount_le_msteps (mIsLambdaI_msteps hli pm) pvm2), vc, pvc, nvc, rfl⟩
theorem mNormal_mSub_var (σ : Nat → MTerm) (hv : ∀ i, ∃ j, σ i = .var j) (hn : MNormal v) : MNormal (mSub σ v) := by
  induction v generalizing σ with
  | var i => obtain ⟨j, hj⟩ := hv i; rw [mSub, hj]; rintro ⟨_, s⟩; cases s
  | lam _ ih => rintro ⟨_, s⟩; cases s with | lam q => exact ih (upSub σ) (fun i => by cases i with | zero => exact ⟨0, rfl⟩ | succ j => obtain ⟨r, hr⟩ := hv j; exact ⟨r + 1, by simp [upSub, hr, mRen]⟩) (fun ⟨u, hu⟩ => hn ⟨.lam u, .lam hu⟩) ⟨_, q⟩
  | tau _ ih => rintro ⟨_, s⟩; cases s with | tau q => exact ih σ hv (fun ⟨u, hu⟩ => hn ⟨.tau u, .tau hu⟩) ⟨_, q⟩
  | app f a il ir =>
    rintro ⟨_, s⟩; generalize he : mSub σ (.app f a) = e at s
    cases s with
    | beta => (cases f with | var i => obtain ⟨j, hj⟩ := hv i; simp [mSub, hj] at he | lam _ => exact hn ⟨_, .beta⟩ | app _ _ | tau _ => cases he)
    | tauApp => (cases f with | var i => obtain ⟨j, hj⟩ := hv i; simp [mSub, hj] at he | tau _ => exact hn ⟨_, .tauApp⟩ | app _ _ | lam _ => cases he)
    | lam _ | tau _ => cases he | appL q => cases he; exact il σ hv (fun ⟨u, hu⟩ => hn ⟨.app u a, .appL hu⟩) ⟨_, q⟩ | appR q => cases he; exact ir σ hv (fun ⟨u, hu⟩ => hn ⟨.app f u, .appR hu⟩) ⟨_, q⟩
theorem HasMNF.ren (ρ : Nat → Nat) (hn : HasMNF m n) : HasMNF (mRen ρ m) n := by obtain ⟨v, hp, hnv, hc⟩ := hn; exact ⟨mRen ρ v, msteps_mRen ρ hp, (mRen_eq_mSub ρ v).symm ▸ mNormal_mSub_var _ (fun i => ⟨ρ i, rfl⟩) hnv, by rw [mCount_mRen, hc]⟩
theorem HasMNF.app_var (x : Nat) (hn : HasMNF m n) : HasMNF (.app m (.var x)) n := by
  obtain ⟨v, hp, hnv, hc⟩ := hn
  have aux : ∀ v, MNormal v → ∃ w, MSteps (.app v (.var x)) w ∧ MNormal w ∧ mCount w = mCount v := fun v => by
    induction v with
    | var i => intro _; exact ⟨.app (.var i) (.var x), .refl, (by rintro ⟨_, s⟩; cases s with | appL q => cases q | appR q => cases q), rfl⟩
    | lam b => intro hnb; exact ⟨mSubst 0 (.var x) b, .next .beta .refl, mNormal_mSub_var (substEnv 0 (.var x)) (fun i => by cases i <;> simp [substEnv]) (fun ⟨u, hu⟩ => hnb ⟨.lam u, .lam hu⟩), by rw [mCount_mSubst]; simp [mCount]⟩
    | app f a => intro hna; exact ⟨.app (.app f a) (.var x), .refl, (by rintro ⟨_, s⟩; cases s with | appL q => exact hna ⟨_, q⟩ | appR q => cases q), by simp [mCount]⟩
    | tau _ ih => intro hnt; obtain ⟨w, pw, nw, cw⟩ := ih (fun ⟨u, hu⟩ => hnt ⟨.tau u, .tau hu⟩); exact ⟨.tau w, .next .tauApp pw.tau, (by rintro ⟨_, hu⟩; cases hu with | tau q => exact nw ⟨_, q⟩), by simp [mCount, cw]⟩
  obtain ⟨w, pw, nw, cw⟩ := aux v hnv; exact ⟨w, hp.appL.trans pw, nw, cw.trans hc⟩
theorem HasMNF.of_app_var (hli : mIsLambdaI m) (x : Nat) (hn : HasMNF (.app m (.var x)) n) : HasMNF m n := by have hli' : mIsLambdaI (.app m (.var x)) := (by unfold mIsLambdaI at hli ⊢; simp [erase, isLambdaI, hli]); obtain ⟨k, _, hk⟩ := hn.subterm hli' (.appL .here); exact (hn.unique hli' (hk.app_var x)) ▸ hk

inductive DropLe : MTerm → MTerm → Prop where | var : DropLe (.var i) (.var i) | lam : DropLe b b' → DropLe (.lam b) (.lam b') | app : DropLe f f' → DropLe a a' → DropLe (.app f a) (.app f' a') | tau : DropLe m m' → DropLe (.tau m) (.tau m') | drop : DropLe m m' → DropLe (.tau m) m'
def DropOne (m m' : MTerm) : Prop := DropLe m m' ∧ mCount m = mCount m' + 1
theorem DropLe.refl (m : MTerm) : DropLe m m := by induction m with | var _ => exact .var | lam _ ih => exact .lam ih | app _ _ il ir => exact .app il ir | tau _ ih => exact .tau ih
theorem DropLe.erase_eq (h : DropLe m m') : erase m = erase m' := by induction h with | var => rfl | lam _ ih => exact congrArg Term.lam ih | app _ _ il ir => exact app_eq il ir | tau _ ih => exact ih | drop _ ih => exact ih
theorem DropLe.mCount_le (h : DropLe m m') : mCount m' ≤ mCount m := by induction h with | var => exact Nat.le_refl _ | lam _ ih => exact ih | app _ _ il ir => simp [mCount]; omega | tau _ ih => simp [mCount]; omega | drop _ ih => simp [mCount]; omega
theorem DropLe.mRen (ρ : Nat → Nat) (h : DropLe m m') : DropLe (mRen ρ m) (mRen ρ m') := by induction h generalizing ρ with | var => exact .var | lam _ ih => exact .lam (ih _) | app _ _ il ir => exact .app (il _) (ir _) | tau _ ih => exact .tau (ih _) | drop _ ih => exact .drop (ih _)
theorem DropLe.mSub {σ τ : Nat → MTerm} (h1 : ∀ i, DropLe (σ i) (τ i)) (h2 : DropLe m m') : DropLe (mSub σ m) (mSub τ m') := by induction h2 generalizing σ τ with | var => exact h1 _ | lam _ ih => exact .lam (ih fun i => by cases i with | zero => exact .var | succ j => exact (h1 j).mRen Nat.succ) | app _ _ il ir => exact .app (il h1) (ir h1) | tau _ ih => exact .tau (ih h1) | drop _ ih => exact .drop (ih h1)
def tauN : Nat → MTerm → MTerm | 0, u => u | n + 1, u => .tau (tauN n u)
theorem DropLe.lift_step (hli : mIsLambdaI m) (hd : DropLe m m') (hs : MStep m' m'') : ∃ m2, MSteps m m2 ∧ DropLe m2 m'' ∧ mCount m - mCount m' ≤ mCount m2 - mCount m'' := by
  have peelLam : ∀ {x b' a}, DropLe x (.lam b') → ∃ n b, MSteps (.app x a) (tauN n (.app (.lam b) a)) ∧ DropLe b b' ∧ mCount x = n + mCount b := by intro x b' a h; generalize heq : MTerm.lam b' = y at h; induction h with | lam hb => cases heq; exact ⟨0, _, .refl, hb, by simp [mCount]⟩ | drop _ ih => obtain ⟨n, b, ps, hb, hc⟩ := ih heq; exact ⟨n + 1, b, .next .tauApp ps.tau, hb, by simp [mCount, hc]; omega⟩ | _ => cases heq
  have peelTau : ∀ {x f' a}, DropLe x (.tau f') → ∃ n f, MSteps (.app x a) (tauN n (.app (.tau f) a)) ∧ DropLe f f' ∧ mCount x = n + mCount f + 1 := by intro x f' a h; generalize heq : MTerm.tau f' = y at h; induction h with | tau hf => cases heq; exact ⟨0, _, .refl, hf, by simp [mCount]⟩ | drop _ ih => obtain ⟨n, f, ps, hf, hc⟩ := ih heq; exact ⟨n + 1, f, .next .tauApp ps.tau, hf, by simp [mCount, hc]; omega⟩ | _ => cases heq
  have tn_drop : ∀ n {u v}, DropLe u v → DropLe (tauN n u) v := by intro n; induction n with | zero => exact fun h => h | succ _ ih => exact fun h => .drop (ih h)
  have tn_cnt : ∀ n u, mCount (tauN n u) = n + mCount u := fun n u => by induction n with | zero => simp [tauN] | succ _ ih => simp [tauN, mCount, ih]; omega
  have tn_step : ∀ n {u v}, MStep u v → MStep (tauN n u) (tauN n v) := by intro n; induction n with | zero => exact fun h => h | succ _ ih => exact fun h => .tau (ih h)
  induction hd generalizing m'' with
  | var => cases hs
  | drop hd ih => obtain ⟨m2, ps, hd2, _⟩ := ih hli hs; have := hd.mCount_le; have := hd2.mCount_le; exact ⟨.tau m2, ps.tau, .drop hd2, by simp [mCount]; omega⟩
  | tau hd ih => cases hs with | tau hs' => obtain ⟨m2, ps, hd2, _⟩ := ih hli hs'; have := hd.mCount_le; have := hd2.mCount_le; exact ⟨.tau m2, ps.tau, .tau hd2, by simp [mCount]; omega⟩
  | lam hd ih => cases hs with | lam hs' => simp only [mIsLambdaI, erase, isLambdaI, Bool.and_eq_true] at hli; obtain ⟨m2, ps, hd2, hgap⟩ := ih hli.2 hs'; exact ⟨.lam m2, ps.lam, .lam hd2, hgap⟩
  | @app f f' a a' hf ha ihf iha => cases hs with
    | @beta b' _ =>
      obtain ⟨n, b, ps, hb, hcf⟩ := peelLam hf
      refine ⟨tauN n (mSubst 0 a b), ps.trans (.next (tn_step n .beta) .refl), tn_drop n (hb.mSub (fun i => by cases i with | zero => exact ha | succ _ => exact .var)), ?_⟩
      have hfl : erase f = Term.lam (erase b) := by rw [hf.erase_eq, erase, hb.erase_eq]
      simp only [mIsLambdaI, erase, hfl, isLambdaI, Bool.and_eq_true, decide_eq_true_eq] at hli
      have huf : mUses 0 b = mUses 0 b' := by rw [mUses_eq, mUses_eq, hb.erase_eq]
      have hpos : 0 < mUses 0 b' := by rw [← huf, mUses_eq]; exact hli.1.1
      rw [tn_cnt, mCount_mSubst, mCount_mSubst, huf]; simp only [mCount, hcf]
      have h1 := hb.mCount_le; have h2 := ha.mCount_le; have := Nat.le_mul_of_pos_left (mCount a - mCount a') hpos
      have : mUses 0 b' * mCount a = mUses 0 b' * mCount a' + mUses 0 b' * (mCount a - mCount a') := by rw [← Nat.mul_add, Nat.add_sub_of_le h2]
      omega
    | @tauApp g' _ => obtain ⟨n, g, ps, hg, hcf⟩ := peelTau hf; refine ⟨tauN n (.tau (.app g a)), ps.trans (.next (tn_step n .tauApp) .refl), tn_drop n (.tau (.app hg ha)), ?_⟩; rw [tn_cnt]; simp only [mCount, hcf]; have := hg.mCount_le; have := ha.mCount_le; omega
    | appL hl => simp only [mIsLambdaI, erase, isLambdaI, Bool.and_eq_true] at hli; obtain ⟨f2, pf, hdf, _⟩ := ihf hli.1 hl; have := hf.mCount_le; have := ha.mCount_le; have := hdf.mCount_le; exact ⟨.app f2 a, pf.appL, .app hdf ha, by simp [mCount]; omega⟩
    | appR hr => simp only [mIsLambdaI, erase, isLambdaI, Bool.and_eq_true] at hli; obtain ⟨a2, pa, hda, _⟩ := iha hli.2 hr; have := hf.mCount_le; have := ha.mCount_le; have := hda.mCount_le; exact ⟨.app f a2, pa.appR, .app hf hda, by simp [mCount]; omega⟩
theorem HasMNF.drop_le (hli : mIsLambdaI m) (hd : DropLe m m') (hn : HasMNF m n) : ∃ k, k + (mCount m - mCount m') ≤ n ∧ HasMNF m' k := by
  have hsn := hn.msn hli; have hsn' : MSN m' := mterm_sn (by rw [← hd.erase_eq]; obtain ⟨v, pv, nv, _⟩ := hn; exact lambdaI_sn hli ⟨erase v, msteps_erase pv, mnormal_erase nv⟩); obtain ⟨v', pv', nv'⟩ := hsn'.exists_nf
  have aux : ∀ a' b', MSteps a' b' → ∀ a, mIsLambdaI a → DropLe a a' → ∃ b, MSteps a b ∧ DropLe b b' ∧ mCount a - mCount a' ≤ mCount b - mCount b' := fun a' b' hp => by induction hp with | refl => exact fun a _ hda => ⟨a, .refl, hda, Nat.le_refl _⟩ | next st _ ih => intro a hla hda; obtain ⟨a1, pa1, hd1, hg1⟩ := hda.lift_step hla st; obtain ⟨b, pb, hdb, hg2⟩ := ih a1 (mIsLambdaI_msteps hla pa1) hd1; exact ⟨b, pa1.trans pb, hdb, Nat.le_trans hg1 hg2⟩
  obtain ⟨m2, pm2, hd2, hgap⟩ := aux m' v' pv' m hli hd; obtain ⟨vm, pvm, nvm, cvm⟩ := hn; obtain ⟨vm2, pvm2, nvm2⟩ := (hsn.of_msteps pm2).exists_nf
  have eq := mterm_unique_nf hsn (pm2.trans pvm2) nvm2 pvm nvm; have hle := mCount_le_msteps (mIsLambdaI_msteps hli pm2) pvm2; have hle2 := hd2.mCount_le; exact ⟨mCount v', by rw [← cvm, ← eq]; omega, v', pv', nv', rfl⟩
theorem HasMNF.dropOne_lt (hli : mIsLambdaI m) (hd : DropOne m m') (hn : HasMNF m n) : ∃ k, k < n ∧ HasMNF m' k := by obtain ⟨k, hk, hmnf⟩ := hn.drop_le hli hd.1; have := hd.2; exact ⟨k, by omega, hmnf⟩

inductive Sim : MTerm → MTerm → Nat → Prop where | refl : Sim m m 0 | fwd : MStep m1 m2 → Sim m1 m2 0 | bwd : mIsLambdaI m2 → MStep m2 m1 → Sim m1 m2 0 | drop : DropLe m1 m2 → Sim m1 m2 (mCount m1 - mCount m2) | trans : Sim m1 m2 d1 → Sim m2 m3 d2 → Sim m1 m3 (d1 + d2)
theorem Sim.of_msteps (p : MSteps m1 m2) : Sim m1 m2 0 := by induction p with | refl => exact .refl | next s _ ih => simpa using Sim.trans (.fwd s) ih
theorem Sim.appR (h : Sim a1 a2 d) (hf : mIsLambdaI f) : Sim (.app f a1) (.app f a2) d := by induction h with | refl => exact .refl | fwd s => exact .fwd (.appR s) | bwd hli s => exact .bwd (by unfold mIsLambdaI at hf hli ⊢; simp [erase, isLambdaI, hf, hli]) (.appR s) | @drop x y hd => rw [show mCount x - mCount y = mCount (.app f x) - mCount (.app f y) by simp [mCount]; omega]; exact .drop (.app (.refl f) hd) | trans _ _ i1 i2 => exact .trans i1 i2
theorem Sim.sound (h : Sim m1 m2 d) (hli : mIsLambdaI m1) (hn : HasMNF m1 n) : ∃ k, k + d ≤ n ∧ HasMNF m2 k ∧ mIsLambdaI m2 := by induction h generalizing n with | refl => exact ⟨n, Nat.le_refl _, hn, hli⟩ | fwd s => exact ⟨n, Nat.le_refl _, hn.step_fwd hli s, mIsLambdaI_mstep hli s⟩ | bwd hli2 s => exact ⟨n, Nat.le_refl _, hn.step_bwd s, hli2⟩ | drop hd => obtain ⟨k, hk, hmnf⟩ := hn.drop_le hli hd; exact ⟨k, hk, hmnf, by unfold mIsLambdaI; rw [← hd.erase_eq]; exact hli⟩ | trans _ _ i1 i2 => obtain ⟨k1, hk1, hn1, hli1⟩ := i1 hli hn; obtain ⟨k2, hk2, hn2, hli2⟩ := i2 hli1 hn1; exact ⟨k2, by omega, hn2, hli2⟩

def Down (m1 m2 : MTerm) (d : Nat) : Prop := ∀ n, HasMNF m1 n → ∃ k, k + d ≤ n ∧ HasMNF m2 k
theorem Down.trans (h1 : Down a b d1) (h2 : Down b c d2) : Down a c (d1 + d2) := fun n hn => by obtain ⟨k1, hk1, h1'⟩ := h1 n hn; obtain ⟨k2, hk2, h2'⟩ := h2 k1 h1'; exact ⟨k2, by omega, h2'⟩
def Cut0 (m1 m2 : MTerm) : Prop := ∃ (σ : Nat → MTerm) (c : MTerm), (∀ i, mIsLambdaI (σ i)) ∧ mIsLambdaI c ∧ MSteps (mSub σ c) m1 ∧ mRen (fun _ => 0) c = m2
theorem Cut0.toDown (h : Cut0 m1 m2) : Down m1 m2 0 := fun n hn => by obtain ⟨σ, c, hσ, hc, hp, hr⟩ := h; obtain ⟨v, pv, nv, cv⟩ := hn; obtain ⟨k, hk, hkc⟩ := HasMNF.sub_cut (mIsLambdaI_mSub hσ hc) ⟨v, hp.trans pv, nv, cv⟩; exact ⟨k, by omega, hr ▸ hkc.ren (fun _ => 0)⟩
theorem Cut0.hole (h : mIsLambdaI m) : Cut0 m (.var 0) := ⟨fun _ => m, .var 0, fun _ => h, rfl, .refl, rfl⟩
theorem Cut0.of_eq (h : mIsLambdaI m) (hr : mRen (fun _ => 0) m = m) : Cut0 m m := ⟨MTerm.var, m, fun _ => rfl, h, by rw [mSub_id]; exact .refl, hr⟩
theorem Cut0.app (hf : Cut0 f1 f2) (ha : Cut0 a1 a2) : Cut0 (.app f1 a1) (.app f2 a2) := by
  obtain ⟨σ1, c1, hs1, hc1, hp1, hr1⟩ := hf; obtain ⟨σ2, c2, hs2, hc2, hp2, hr2⟩ := ha; let σ : Nat → MTerm := fun i => if i % 2 = 0 then σ1 (i / 2) else σ2 (i / 2)
  refine ⟨σ, .app (mRen (2 * ·) c1) (mRen (fun i => 2 * i + 1) c2), fun i => by dsimp [σ]; split; exact hs1 _; exact hs2 _, by unfold mIsLambdaI; simp only [erase, isLambdaI, Bool.and_eq_true]; exact ⟨mIsLambdaI_mRen _ hc1, mIsLambdaI_mRen _ hc2⟩, ?_, by simp only [mRen, mRen_comp, hr1, hr2]⟩
  simp only [mSub, mSub_mRen]; rw [mSub_ext (fun i => by simp [σ] : ∀ i, σ (2 * i) = σ1 i) c1, mSub_ext (fun i => by simp [σ, show (2 * i + 1) / 2 = i by omega] : ∀ i, σ (2 * i + 1) = σ2 i) c2]; exact hp1.appL.trans hp2.appR
theorem Cut0.msteps_right (h : Cut0 m1 m2) (p : MSteps m1 m1') : Cut0 m1' m2 := by obtain ⟨σ, c, hs, hc, hp, hr⟩ := h; exact ⟨σ, c, hs, hc, hp.trans p, hr⟩

-- 4. Composition words (`compM`), `BTM C` law environment, and structural `CAtom` verifier
def bTerm (rev : Bool) : Term := if rev then .lam (.lam (.lam (.app (.var 1) (.app (.var 2) (.var 0))))) else .lam (.lam (.lam (.app (.var 2) (.app (.var 1) (.var 0)))))
def bBody (rev : Bool) : Term := if rev then .lam (.lam (.app (.var 1) (.app (.var 2) (.var 0)))) else .lam (.lam (.app (.var 2) (.app (.var 1) (.var 0))))
def lawTarget (rev : Bool) : Term := .app (.var 0) (.app (.var 0) (.lam (.app (.var 1) (bBody rev))))
def applyM (w : List MTerm) (z : MTerm) : MTerm := w.foldr MTerm.app z
def compM : List MTerm → MTerm | [f] => f | w => .lam (w.foldr (fun f acc => .app (mLift0 f) acc) (.var 0))
theorem app_compM (w : List MTerm) (z : MTerm) : MSteps (.app (compM w) z) (applyM w z) := by
  have sf : ∀ fs z, mSubst 0 z (fs.foldr (fun f acc => .app (mLift0 f) acc) (.var 0)) = applyM fs z := fun fs z => by induction fs with | nil => rfl | cons _ _ ih => simp [List.foldr, mSubst, mSub, mSubst_mLift0, ih, applyM]
  match w with | [_] => exact .refl | [] => exact .next .beta .refl | f1 :: f2 :: rest => change MSteps (.app (.lam _) z) _; rw [← sf (f1 :: f2 :: rest) z]; exact .next .beta .refl
theorem mIsLambdaI_compM {w : List MTerm} (hw : ∀ f ∈ w, mIsLambdaI f) : mIsLambdaI (compM w) := by
  have aux : ∀ (fs : List MTerm), (∀ f ∈ fs, mIsLambdaI f) → 0 < Limb.Height.uses 0 (erase (fs.foldr (fun f acc => .app (mLift0 f) acc) (.var 0))) ∧ isLambdaI (erase (fs.foldr (fun f acc => .app (mLift0 f) acc) (.var 0))) = true := fun fs => by induction fs with | nil => intro _; simp [erase, Limb.Height.uses, isLambdaI] | cons f rest ih => intro hfs; obtain ⟨hu, hl⟩ := ih (fun x hx => hfs x (by simp [hx])); have hf := mIsLambdaI_mRen Nat.succ (hfs f (by simp)); simp only [List.foldr, erase, Limb.Height.uses, isLambdaI, Bool.and_eq_true]; exact ⟨by omega, hf, hl⟩
  match w with | [f] => exact hw f (by simp) | [] => simp [compM, mIsLambdaI, erase, isLambdaI, Limb.Height.uses] | f1 :: f2 :: rest => obtain ⟨hu, hl⟩ := aux (f1 :: f2 :: rest) hw; simp only [compM, mIsLambdaI, erase, isLambdaI, Bool.and_eq_true, decide_eq_true_eq]; exact ⟨hu, hl⟩
inductive CutList : List MTerm → List MTerm → Prop where | nil : CutList [] [] | cons : Cut0 x y → CutList xs ys → CutList (x :: xs) (y :: ys)
theorem CutList.append {a1 a2 b1 b2 : List MTerm} (h1 : CutList a1 a2) (h2 : CutList b1 b2) : CutList (a1 ++ b1) (a2 ++ b2) := by induction h1 with | nil => exact h2 | cons hc _ ih => exact .cons hc ih
theorem Cut0.compM_list {ws1 ws2 : List MTerm} (h : CutList ws1 ws2) : Cut0 (compM ws1) (compM ws2) := by
  have fold_cut : ∀ xs ys, CutList xs ys → ∃ (σ : Nat → MTerm) (c : MTerm), (∀ i, mIsLambdaI (σ i)) ∧ 0 < Limb.Height.uses 0 (erase c) ∧ mIsLambdaI c ∧ MSteps (mSub (upSub σ) c) (xs.foldr (fun f acc => .app (mLift0 f) acc) (.var 0)) ∧ mRen (liftRen (fun _ => 0)) c = ys.foldr (fun f acc => .app (mLift0 f) acc) (.var 0) := fun xs ys hxy => by
    induction hxy with
    | nil => exact ⟨MTerm.var, .var 0, fun _ => rfl, by simp [erase, Limb.Height.uses], rfl, .refl, rfl⟩
    | cons h1 _ ih =>
      obtain ⟨σ1, c1, hs1, hc1, hp1, hr1⟩ := h1; obtain ⟨σ2, c2, hs2, hu2, hc2, hp2, hr2⟩ := ih
      let σ : Nat → MTerm := fun i => if i % 2 = 0 then σ1 (i / 2) else σ2 (i / 2); let c := MTerm.app (mLift0 (mRen (2 * ·) c1)) (mRen (liftRen (fun i => 2 * i + 1)) c2)
      refine ⟨σ, c, fun i => by dsimp [σ]; split; exact hs1 _; exact hs2 _, by have := uses_mRen_eq c2 (liftRen (fun i => 2 * i + 1)) 0 (fun j => by cases j <;> simp [liftRen]); simp only [c, erase, Limb.Height.uses]; omega, by unfold mIsLambdaI; simp only [c, erase, isLambdaI, Bool.and_eq_true]; exact ⟨mIsLambdaI_mRen _ (mIsLambdaI_mRen _ hc1), mIsLambdaI_mRen _ hc2⟩, ?_, ?_⟩
      · simp only [c, mSub, mLift0, mSub_mRen]; rw [show mSub (fun i => upSub σ (Nat.succ (2 * i))) c1 = mLift0 (mSub σ1 c1) by rw [mLift0, mRen_mSub]; exact mSub_ext (fun i => by simp [upSub, σ]) c1, show mSub (fun i => upSub σ (liftRen (fun i => 2 * i + 1) i)) c2 = mSub (upSub σ2) c2 from mSub_ext (fun i => by cases i with | zero => rfl | succ j => simp [upSub, liftRen, σ, show (2 * j + 1) / 2 = j by omega]) c2]; exact (msteps_mRen Nat.succ hp1).appL.trans hp2.appR
      · simp only [c, mRen, mLift0, mRen_comp]; rw [show mRen (fun i => liftRen (fun _ => 0) (Nat.succ (2 * i))) c1 = mRen Nat.succ (mRen (fun _ => 0) c1) by rw [mRen_comp]; exact mRen_ext (fun _ => rfl) c1, mRen_ext (fun i => by cases i <;> rfl : ∀ i, liftRen (fun _ => 0) (liftRen (fun i => 2 * i + 1) i) = liftRen (fun _ => 0) i) c2, hr1, hr2]; rfl
  match ws1, ws2, h with | [_], [_], .cons h1 .nil => exact h1 | [], [], .nil => exact ⟨MTerm.var, .lam (.var 0), fun _ => rfl, by simp [mIsLambdaI, erase, isLambdaI, Limb.Height.uses], .refl, rfl⟩ | _ :: _ :: _, _ :: _ :: _, h => obtain ⟨σ, c, hs, hu, hc, hp, hr⟩ := fold_cut _ _ h; exact ⟨σ, .lam c, hs, by unfold mIsLambdaI at hc ⊢; simp [erase, isLambdaI, hu, hc], hp.lam, by simp [compM, mRen, hr]⟩

abbrev Bm (rev : Bool) : MTerm := ofTerm (bTerm rev)
theorem mIsLambdaI_Bm (rev : Bool) : mIsLambdaI (Bm rev) := by cases rev <;> rfl
theorem mRen_Bm (rev : Bool) (ρ : Nat → Nat) : mRen ρ (Bm rev) = Bm rev := by cases rev <;> rfl
theorem inScope_mRen (k : Nat) (t : Term) (h : inScope k t = true) (ρ : Nat → Nat) (hρ : ∀ i < k, ρ i = i) : mRen ρ (ofTerm t) = ofTerm t := by induction t generalizing k ρ with | var i => simp only [inScope, decide_eq_true_eq] at h; simp [ofTerm, mRen, hρ i h] | lam _ ih => exact congrArg MTerm.lam (ih (k + 1) h (liftRen ρ) (fun i hi => by cases i with | zero => rfl | succ j => simp [liftRen, hρ j (by omega)])) | app _ _ il ir => simp only [inScope, Bool.and_eq_true] at h; simp [ofTerm, mRen, il k h.1 ρ hρ, ir k h.2 ρ hρ]
theorem mRen_compM (ρ : Nat → Nat) (w : List MTerm) : mRen ρ (compM w) = compM (w.map (mRen ρ)) := by
  have hf : ∀ (fs : List MTerm), mRen (liftRen ρ) (fs.foldr (fun f acc => .app (mLift0 f) acc) (.var 0)) = (fs.map (mRen ρ)).foldr (fun f acc => .app (mLift0 f) acc) (.var 0) := fun fs => by induction fs with | nil => rfl | cons f _ ih => simp only [List.map_cons, List.foldr, mRen, mLift0, mRen_comp, ih]; exact congrArg (fun x => MTerm.app x _) (mRen_ext (fun _ => rfl) f)
  match w with | [] => rfl | [_] => rfl | a :: b :: r => exact congrArg MTerm.lam (hf (a :: b :: r))
theorem applyM_append (u v : List MTerm) (z : MTerm) : applyM (u ++ v) z = applyM u (applyM v z) := by induction u with | nil => rfl | cons _ _ ih => simp only [List.cons_append, applyM, List.foldr] at ih ⊢; rw [ih]
theorem applyM_map_lift (fs : List MTerm) (z : MTerm) : applyM (fs.map mLift0) z = fs.foldr (fun f acc => .app (mLift0 f) acc) z := by induction fs with | nil => rfl | cons _ _ ih => simp only [List.map_cons, applyM, List.foldr] at ih ⊢; rw [ih]

theorem box_msteps (rev : Bool) {u x : List MTerm} (hu : u ≠ []) (hx : x ≠ []) : MSteps (.app (.app (Bm rev) (compM u)) (compM x)) (compM (if rev then x ++ u else u ++ x)) := by
  have sub1 : ∀ U X, mSubst 1 (mLift0 X) (mLift0 (mLift0 U)) = mLift0 U := fun U X => by simp only [mSubst, mLift0, mSub_mRen, mRen_comp]; rw [mSub_ext (fun i => by simp [substEnv] : ∀ i, substEnv 1 (mRen Nat.succ X) (i + 1 + 1) = .var (i + 1)) U, ← mRen_eq_mSub]
  have b2 : ∀ U X, MSteps (.app (.app (Bm rev) U) X) (.lam (if rev then .app (mLift0 X) (.app (mLift0 U) (.var 0)) else .app (mLift0 U) (.app (mLift0 X) (.var 0)))) := fun U X => by
    cases rev with
    | true =>
      have e1 : mSubst 0 U (.lam (.lam (.app (.var 1) (.app (.var 2) (.var 0))))) = .lam (.lam (.app (.var 1) (.app (mLift0 (mLift0 U)) (.var 0)))) := by simp [mSubst, mSub, upSub, substEnv, mRen]
      have e2 : mSubst 0 X (.lam (.app (.var 1) (.app (mLift0 (mLift0 U)) (.var 0)))) = .lam (.app (mLift0 X) (.app (mLift0 U) (.var 0))) := by simp only [mSubst, mSub, upSub, substEnv]; rw [mSub_ext (upSub_substEnv 0 X)]; exact congrArg MTerm.lam (congrArg (MTerm.app (mLift0 X)) (congrArg (fun t => MTerm.app t (.var 0)) (sub1 U X)))
      exact .next (.appL (e1 ▸ MStep.beta)) (.next (e2 ▸ MStep.beta) .refl)
    | false =>
      have e1 : mSubst 0 U (.lam (.lam (.app (.var 2) (.app (.var 1) (.var 0))))) = .lam (.lam (.app (mLift0 (mLift0 U)) (.app (.var 1) (.var 0)))) := by simp [mSubst, mSub, upSub, substEnv, mRen]
      have e2 : mSubst 0 X (.lam (.app (mLift0 (mLift0 U)) (.app (.var 1) (.var 0)))) = .lam (.app (mLift0 U) (.app (mLift0 X) (.var 0))) := by simp only [mSubst, mSub, upSub, substEnv]; rw [mSub_ext (upSub_substEnv 0 X)]; exact congrArg MTerm.lam (congrArg (fun t => MTerm.app t (.app (mLift0 X) (.var 0))) (sub1 U X))
      exact .next (.appL (e1 ▸ MStep.beta)) (.next (e2 ▸ MStep.beta) .refl)
  have joinW : ∀ a b : List MTerm, a ≠ [] → b ≠ [] → MSteps (.lam (.app (mLift0 (compM a)) (.app (mLift0 (compM b)) (.var 0)))) (compM (a ++ b)) := fun a b ha hb => by
    have p1 : MSteps (.app (mLift0 (compM b)) (.var 0)) (applyM (b.map mLift0) (.var 0)) := by change MSteps (.app (mRen Nat.succ (compM b)) _) _; rw [mRen_compM]; exact app_compM _ _
    have p2 : MSteps (.app (mLift0 (compM a)) (applyM (b.map mLift0) (.var 0))) (applyM (a.map mLift0) (applyM (b.map mLift0) (.var 0))) := by change MSteps (.app (mRen Nat.succ (compM a)) _) _; rw [mRen_compM]; exact app_compM _ _
    have eqc : MTerm.lam (applyM (a.map mLift0) (applyM (b.map mLift0) (.var 0))) = compM (a ++ b) := by rw [← applyM_append, ← List.map_append, applyM_map_lift]; cases a with | nil => exact False.elim (ha rfl) | cons _ ar => (cases b with | nil => exact False.elim (hb rfl) | cons _ _ => cases ar <;> rfl)
    exact eqc ▸ (p1.appR.trans p2).lam
  cases rev with | true => exact (b2 (compM u) (compM x)).trans (joinW x u hx hu) | false => exact (b2 (compM u) (compM x)).trans (joinW u x hu hx)

structure CompEnv (rev : Bool) where
  body : Term
  hF_li : isLambdaI (.lam body) = true
  hF_cl : inScope 0 (.lam body) = true
  hlaw : Steps body (lawTarget rev)
def CompEnv.Am {rev} (E : CompEnv rev) : MTerm := .lam (.tau (ofTerm E.body))
def CompEnv.Aw {rev} (E : CompEnv rev) : MTerm := compM [E.Am, Bm rev, Bm rev]
theorem CompEnv.hAm_li {rev} (E : CompEnv rev) : mIsLambdaI E.Am := by unfold mIsLambdaI; simp [CompEnv.Am, erase, erase_ofTerm, E.hF_li]
theorem CompEnv.hAm_cl {rev} (E : CompEnv rev) : mRen (fun _ => 0) E.Am = E.Am := by simp only [CompEnv.Am, mRen, MTerm.lam.injEq, MTerm.tau.injEq]; exact inScope_mRen 1 E.body E.hF_cl _ (fun i hi => by cases i; rfl; omega)
theorem CompEnv.hAw_li {rev} (E : CompEnv rev) : mIsLambdaI E.Aw := mIsLambdaI_compM (fun f hf => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hf; rcases hf with rfl | rfl | rfl; exact E.hAm_li; exact mIsLambdaI_Bm rev; exact mIsLambdaI_Bm rev)
theorem CompEnv.hAw_cl {rev} (E : CompEnv rev) : mRen (fun _ => 0) E.Aw = E.Aw := by rw [CompEnv.Aw, mRen_compM]; simp [E.hAm_cl, mRen_Bm]

theorem CompEnv.am_step {rev} (E : CompEnv rev) {X : MTerm} (hX : mIsLambdaI X) : Sim (.app E.Am X) (.app X (.app X (compM [X, Bm rev]))) 1 := by
  have h1 : MSteps (.app E.Am X) (.tau (.app X (.app X (.lam (.app (mLift0 X) (ofTerm (bBody rev))))))) := by have hsub : mSubst 0 X (ofTerm (lawTarget rev)) = .app X (.app X (.lam (.app (mLift0 X) (ofTerm (bBody rev))))) := (by cases rev <;> simp [lawTarget, bBody, ofTerm, mSubst, mSub, upSub, substEnv, mLift0, mRen]); exact .next .beta (.tau (hsub ▸ msteps_mSub (substEnv 0 X) (msteps_ofTerm E.hlaw)))
  have hB0 : MStep (.app (Bm rev) (.var 0)) (ofTerm (bBody rev)) := by cases rev <;> exact .beta
  have h2 : MStep (compM [X, Bm rev]) (.lam (.app (mLift0 X) (ofTerm (bBody rev)))) := by change MStep (.lam (.app (mLift0 X) (.app (mRen Nat.succ (Bm rev)) (.var 0)))) _; rw [mRen_Bm]; exact .lam (.appR hB0)
  have h2_li : mIsLambdaI (.app X (.app X (compM [X, Bm rev]))) := by unfold mIsLambdaI; simp only [erase, isLambdaI, Bool.and_eq_true]; exact ⟨hX, hX, mIsLambdaI_compM (fun f hf => by simp at hf; rcases hf with rfl | rfl; exact hX; exact mIsLambdaI_Bm rev)⟩
  have hdrop : Sim (.tau (.app X (.app X (.lam (.app (mLift0 X) (ofTerm (bBody rev))))))) (.app X (.app X (.lam (.app (mLift0 X) (ofTerm (bBody rev)))))) 1 := by rw [← show mCount (.tau (.app X (.app X (.lam (.app (mLift0 X) (ofTerm (bBody rev))))))) - mCount (.app X (.app X (.lam (.app (mLift0 X) (ofTerm (bBody rev)))))) = 1 by simp [mCount]]; exact .drop (.drop (.refl _))
  simpa using (Sim.of_msteps h1).trans (hdrop.trans (Sim.bwd h2_li (.appR (.appR h2))))

theorem CompEnv.double_sim {rev} (E : CompEnv rev) {u : List MTerm} (hu : u ≠ []) (huli : ∀ f ∈ u, mIsLambdaI f) :
    let X := MTerm.app (Bm rev) (compM u)
    Sim (.app E.Am X) (compM (if rev then [X, Bm rev] ++ u ++ u else u ++ u ++ [X, Bm rev])) 1 := by
  intro X; have hXli : mIsLambdaI X := (by unfold mIsLambdaI; simp only [X, erase, isLambdaI, Bool.and_eq_true]; exact ⟨mIsLambdaI_Bm rev, mIsLambdaI_compM huli⟩)
  have p1 := box_msteps rev hu (by simp : [X, Bm rev] ≠ [])
  have h3 : MSteps (.app X (.app X (compM [X, Bm rev]))) (compM (if rev then [X, Bm rev] ++ u ++ u else u ++ u ++ [X, Bm rev])) := by cases rev with | true => exact p1.appR.trans (by simpa [List.append_assoc] using box_msteps true hu (by simp : ([X, Bm true] ++ u) ≠ [])) | false => exact p1.appR.trans (by simpa [List.append_assoc] using box_msteps false hu (by simp : (u ++ [X, Bm false]) ≠ []))
  simpa using (E.am_step hXli).trans (Sim.of_msteps h3)

inductive CAtom where | a | b | hole | box (w : List CAtom)
mutual
def CAtom.eqb : CAtom → CAtom → Bool | .a, .a | .b, .b | .hole, .hole => true | .box w1, .box w2 => CAtom.eqbList w1 w2 | _, _ => false
def CAtom.eqbList : List CAtom → List CAtom → Bool | [], [] => true | x :: xs, y :: ys => CAtom.eqb x y && CAtom.eqbList xs ys | _, _ => false
end
mutual
theorem CAtom.eqb_eq : ∀ {x y : CAtom}, CAtom.eqb x y = true → x = y | .a, .a, _ | .b, .b, _ | .hole, .hole, _ => rfl | .box _, .box _, h => congrArg CAtom.box (CAtom.eqbList_eq h)
theorem CAtom.eqbList_eq : ∀ {xs ys : List CAtom}, CAtom.eqbList xs ys = true → xs = ys | [], [], _ => rfl | _ :: _, _ :: _, h => by simp only [CAtom.eqbList, Bool.and_eq_true] at h; rw [CAtom.eqb_eq h.1, CAtom.eqbList_eq h.2]
end
def evalAtom (rev : Bool) (Aw : MTerm) : CAtom → MTerm | .a => Aw | .b => Bm rev | .hole => .var 0 | .box w => .app (Bm rev) (compM (w.map (evalAtom rev Aw)))
def evalW (rev : Bool) (Aw : MTerm) (w : List CAtom) : MTerm := compM (w.map (evalAtom rev Aw))
def NonEmptyA : CAtom → Prop | .box w => w ≠ [] ∧ ∀ x ∈ w, NonEmptyA x | _ => True
abbrev NonEmptyW (w : List CAtom) : Prop := w ≠ [] ∧ ∀ x ∈ w, NonEmptyA x
theorem evalAtom_ok {rev} (E : CompEnv rev) : ∀ x : CAtom, mIsLambdaI (evalAtom rev E.Aw x) ∧ mRen (fun _ => 0) (evalAtom rev E.Aw x) = evalAtom rev E.Aw x
  | .a => by simp only [evalAtom]; exact ⟨E.hAw_li, E.hAw_cl⟩ | .b => by simp only [evalAtom]; exact ⟨mIsLambdaI_Bm rev, mRen_Bm rev _⟩ | .hole => by simp only [evalAtom]; exact ⟨rfl, rfl⟩
  | .box w =>
    have ih : ∀ y ∈ w, mIsLambdaI (evalAtom rev E.Aw y) ∧ mRen (fun _ => 0) (evalAtom rev E.Aw y) = evalAtom rev E.Aw y := fun y _ => evalAtom_ok E y
    have hli := mIsLambdaI_compM (fun f hf => by obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hf; exact (ih y hy).1)
    have hcl : mRen (fun _ => 0) (compM (w.map (evalAtom rev E.Aw))) = compM (w.map (evalAtom rev E.Aw)) := by rw [mRen_compM, List.map_map]; congr 1; exact List.map_congr_left (fun y hy => (ih y hy).2)
    ⟨by unfold mIsLambdaI; simp only [evalAtom, erase, isLambdaI, Bool.and_eq_true]; exact ⟨mIsLambdaI_Bm rev, hli⟩, by simp [evalAtom, mRen, mRen_Bm, hcl]⟩
theorem evalW_ok {rev} (E : CompEnv rev) (w : List CAtom) : mIsLambdaI (evalW rev E.Aw w) ∧ mRen (fun _ => 0) (evalW rev E.Aw w) = evalW rev E.Aw w := ⟨mIsLambdaI_compM (fun f hf => by obtain ⟨y, _, rfl⟩ := List.mem_map.mp hf; exact (evalAtom_ok E y).1), by rw [evalW, mRen_compM, List.map_map]; congr 1; exact List.map_congr_left (fun y _ => (evalAtom_ok E y).2)⟩

def isA : CAtom → Nat | .a => 1 | _ => 0
def countA : List CAtom → Nat | [] => 0 | x :: r => isA x + countA r
def doubleW (rev : Bool) (w : List CAtom) : List CAtom := if rev then [.box w, .b] ++ w ++ w else w ++ w ++ [.box w, .b]
def actAtom (rev : Bool) : CAtom → List CAtom → Option (List CAtom) | .a, x => some (doubleW rev [.box x]) | .b, x => some [.box x] | .box u, x => some (if rev then x ++ u else u ++ x) | .hole, _ => none
def actW (rev : Bool) : List CAtom → List CAtom → Option (List CAtom) | [], x => some x | s :: r, x => do actAtom rev s (← actW rev r x)
def exampleW (rev : Bool) : List CAtom := let d := doubleW rev [.a]; let e := doubleW rev d; match actW rev e (e ++ [.b]) with | some e1 => (actW rev e e1).getD [.a] | none => [.a]
theorem nonEmptyW_doubleW (rev : Bool) {w : List CAtom} (hw : NonEmptyW w) : NonEmptyW (doubleW rev w) :=
  ⟨by cases rev <;> simp [doubleW], fun z hz => by
    cases rev with
    | false => simp only [doubleW, Bool.false_eq_true, ↓reduceIte, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hz; rcases hz with (hz | hz) | rfl | rfl; exact hw.2 z hz; exact hw.2 z hz; (simp only [NonEmptyA]; exact hw); simp [NonEmptyA]
    | true => simp only [doubleW, ↓reduceIte, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hz; rcases hz with ((rfl | rfl) | hz) | hz; (simp only [NonEmptyA]; exact hw); simp [NonEmptyA]; exact hw.2 z hz; exact hw.2 z hz⟩
theorem noHole_doubleW (rev : Bool) {w : List CAtom} (hw : ∀ s ∈ w, s ≠ .hole) : ∀ s ∈ doubleW rev w, s ≠ .hole := fun s hs => by
  cases rev with
  | false => simp only [doubleW, Bool.false_eq_true, ↓reduceIte, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hs; rcases hs with (hs | hs) | rfl | rfl; exact hw s hs; exact hw s hs; exact CAtom.noConfusion; exact CAtom.noConfusion
  | true => simp only [doubleW, ↓reduceIte, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hs; rcases hs with ((rfl | rfl) | hs) | hs; exact CAtom.noConfusion; exact CAtom.noConfusion; exact hw s hs; exact hw s hs
theorem evalW_doubleW (rev : Bool) (Aw : MTerm) (w : List CAtom) : evalW rev Aw (doubleW rev w) = compM (if rev then [evalAtom rev Aw (.box w), Bm rev] ++ w.map (evalAtom rev Aw) ++ w.map (evalAtom rev Aw) else w.map (evalAtom rev Aw) ++ w.map (evalAtom rev Aw) ++ [evalAtom rev Aw (.box w), Bm rev]) := by cases rev <;> simp [evalW, doubleW, evalAtom]

theorem actAtom_sim {rev} (E : CompEnv rev) {s : CAtom} {x y : List CAtom} (hs : NonEmptyA s) (hx : NonEmptyW x) (h : actAtom rev s x = some y) :
    NonEmptyW y ∧ Sim (.app (evalAtom rev E.Aw s) (evalW rev E.Aw x)) (evalW rev E.Aw y) (isA s) := by
  cases s with
  | hole => cases h
  | b => cases h; exact ⟨⟨by simp, fun z hz => by simp at hz; subst hz; simp only [NonEmptyA]; exact hx⟩, by simp [evalAtom, evalW, compM, isA]; exact .refl⟩
  | box u =>
    cases h; simp only [NonEmptyA] at hs
    refine ⟨⟨by cases rev <;> simp [hx.1], fun z hz => by cases rev with | false => simp only [Bool.false_eq_true, ↓reduceIte, List.mem_append] at hz; rcases hz with hz | hz; exact hs.2 z hz; exact hx.2 z hz | true => simp only [↓reduceIte, List.mem_append] at hz; rcases hz with hz | hz; exact hx.2 z hz; exact hs.2 z hz⟩, ?_⟩
    have hm := box_msteps rev (by intro e; exact hs.1 (List.map_eq_nil_iff.mp e) : u.map (evalAtom rev E.Aw) ≠ []) (by intro e; exact hx.1 (List.map_eq_nil_iff.mp e) : x.map (evalAtom rev E.Aw) ≠ [])
    cases rev <;> simpa [evalAtom, evalW, List.map_append, isA] using Sim.of_msteps hm
  | a =>
    cases h
    have hAw_step : MSteps (.app E.Aw (evalW rev E.Aw x)) (.app E.Am (.app (Bm rev) (.app (Bm rev) (evalW rev E.Aw x)))) := app_compM [E.Am, Bm rev, Bm rev] _
    have hds := E.double_sim (by simp : [.app (Bm rev) (evalW rev E.Aw x)] ≠ []) (fun f hf => by simp at hf; subst hf; unfold mIsLambdaI; simp only [erase, isLambdaI, Bool.and_eq_true]; exact ⟨mIsLambdaI_Bm rev, (evalW_ok E x).1⟩)
    refine ⟨nonEmptyW_doubleW rev ⟨by simp, fun z hz => by simp at hz; subst hz; simp only [NonEmptyA]; exact hx⟩, ?_⟩
    rw [evalW_doubleW]; simpa [evalAtom, evalW, compM, isA] using (Sim.of_msteps hAw_step).trans hds

theorem actW_sim {rev} (E : CompEnv rev) {w x y : List CAtom} (hw : NonEmptyW w) (hx : NonEmptyW x) (h : actW rev w x = some y) : NonEmptyW y ∧ Sim (.app (evalW rev E.Aw w) (evalW rev E.Aw x)) (evalW rev E.Aw y) (countA w) := by
  have go : ∀ ws, (∀ s ∈ ws, NonEmptyA s) → ∀ y, actW rev ws x = some y → NonEmptyW y ∧ Sim (applyM (ws.map (evalAtom rev E.Aw)) (evalW rev E.Aw x)) (evalW rev E.Aw y) (countA ws) := fun ws => by
    induction ws with | nil => intro _ y hy; cases hy; exact ⟨hx, .refl⟩ | cons s rest ih =>
      intro hws y hy; simp only [actW, Option.bind_eq_bind] at hy
      cases h1 : actW rev rest x with | none => simp [h1] at hy | some x1 => simp only [h1, Option.bind_some] at hy; obtain ⟨hx1, hsim1⟩ := ih (fun z hz => hws z (by simp [hz])) x1 h1; obtain ⟨hy_ne, hsim2⟩ := actAtom_sim E (hws s (by simp)) hx1 hy; exact ⟨hy_ne, by simpa [countA, applyM, List.foldr, Nat.add_comm] using (hsim1.appR (evalAtom_ok E s).1).trans hsim2⟩
  obtain ⟨hy, hsim⟩ := go w hw.2 y h; exact ⟨hy, by simpa [evalW] using (Sim.of_msteps (app_compM (w.map (evalAtom rev E.Aw)) (evalW rev E.Aw x))).trans hsim⟩

theorem compM_splice (p mid q : List MTerm) (hm : mid ≠ []) : MSteps (compM (p ++ [compM mid] ++ q)) (compM (p ++ mid ++ q)) := by
  have hf : ∀ (a b c : List MTerm), MSteps ((a ++ [compM b] ++ c).foldr (fun f acc => .app (mLift0 f) acc) (.var 0)) ((a ++ b ++ c).foldr (fun f acc => .app (mLift0 f) acc) (.var 0)) := fun a b c => by induction a with | nil => simp only [List.nil_append, List.cons_append, ← applyM_map_lift, List.map_append, applyM_append]; change MSteps (.app (mRen Nat.succ (compM b)) _) _; rw [mRen_compM]; exact app_compM _ _ | cons _ _ ih => simp only [List.cons_append, List.foldr]; exact ih.appR
  cases p with
  | nil => cases q with | nil => simp [compM]; exact .refl | cons q1 qr => (cases mid with | nil => exact False.elim (hm rfl) | cons m1 mr => rw [List.nil_append, List.nil_append, show compM (m1 :: mr ++ q1 :: qr) = .lam ((m1 :: mr ++ q1 :: qr).foldr (fun f acc => .app (mLift0 f) acc) (.var 0)) by cases mr <;> rfl]; exact (hf [] (m1 :: mr) (q1 :: qr)).lam)
  | cons p1 pr =>
    have h1 : compM (p1 :: pr ++ [compM mid] ++ q) = .lam ((p1 :: pr ++ [compM mid] ++ q).foldr (fun f acc => .app (mLift0 f) acc) (.var 0)) := by cases pr <;> rfl
    have h2 : compM (p1 :: pr ++ mid ++ q) = .lam ((p1 :: pr ++ mid ++ q).foldr (fun f acc => .app (mLift0 f) acc) (.var 0)) := by cases pr with | nil => (cases mid with | nil => exact False.elim (hm rfl) | cons _ _ => rfl) | cons _ _ => rfl
    rw [h1, h2]; exact (hf (p1 :: pr) mid q).lam

def isHoleA : CAtom → Bool | .hole => true | _ => false
def collapseHoles (w : List CAtom) : List CAtom :=
  let rec go : List CAtom → List CAtom → List CAtom | [], acc => acc.reverse | .hole :: rest, acc => if rest.any isHoleA then acc.reverse ++ (.hole :: (rest.reverse.takeWhile (!isHoleA ·)).reverse) else go rest (.hole :: acc) | s :: rest, acc => go rest (s :: acc)
  go w []
def cutAtom : Nat → CAtom → CAtom | _, .a => .a | _, .b => .b | _, .hole => .hole | 0, .box _ => .hole | d + 1, .box w => .box (collapseHoles (w.map (cutAtom d)))
def cutW (d : Nat) (w : List CAtom) : List CAtom := w.map (cutAtom d)

theorem collapseHoles_cut {rev} (E : CompEnv rev) (f : CAtom → CAtom) (hf : ∀ x, NonEmptyA x → NonEmptyA (f x) ∧ Cut0 (evalAtom rev E.Aw x) (evalAtom rev E.Aw (f x))) {w : List CAtom} (hw : NonEmptyW w) : NonEmptyW (collapseHoles (w.map f)) ∧ Cut0 (evalW rev E.Aw w) (evalW rev E.Aw (collapseHoles (w.map f))) := by
  have mkCL : ∀ xs : List CAtom, (∀ x ∈ xs, NonEmptyA x) → CutList (xs.map (evalAtom rev E.Aw)) ((xs.map f).map (evalAtom rev E.Aw)) := fun xs hxs => by induction xs with | nil => exact .nil | cons x _ ih => exact .cons (hf x (hxs x (by simp))).2 (ih (fun y hy => hxs y (by simp [hy])))
  have aux : ∀ (rest pre : List CAtom), (∀ x ∈ pre, NonEmptyA x) → (∀ x ∈ rest, NonEmptyA x) → (pre ≠ [] ∨ rest ≠ []) → NonEmptyW (collapseHoles.go (rest.map f) (pre.map f)) ∧ Cut0 (evalW rev E.Aw (pre.reverse ++ rest)) (evalW rev E.Aw (collapseHoles.go (rest.map f) (pre.map f))) := fun rest => by
    induction rest with
    | nil => intro pre hpre _ hne; have hneP : pre ≠ [] := (by rcases hne with h | h; exact h; exact False.elim (h rfl)); simp only [List.map_nil, collapseHoles.go, List.append_nil, ← List.map_reverse]; exact ⟨⟨by simp [hneP], fun s hs => by obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hs; exact (hf x (hpre x (List.mem_reverse.mp hx))).1⟩, Cut0.compM_list (mkCL pre.reverse (fun x hx => hpre x (List.mem_reverse.mp hx)))⟩
    | cons hd tl ih =>
      intro pre hpre hrest _; have hhd := hrest hd (by simp); have htl : ∀ x ∈ tl, NonEmptyA x := fun x hx => hrest x (by simp [hx])
      cases hfh : f hd with
      | hole =>
        simp only [List.map_cons, hfh, collapseHoles.go]; by_cases hany : (tl.map f).any isHoleA
        · simp only [hany, ↓reduceIte]
          let tailA := (tl.reverse.takeWhile (fun x => !isHoleA (f x))).reverse; let midA := hd :: (tl.reverse.dropWhile (fun x => !isHoleA (f x))).reverse
          have hsplit : tl = (tl.reverse.dropWhile (fun x => !isHoleA (f x))).reverse ++ tailA := by have h := congrArg List.reverse (List.takeWhile_append_dropWhile (p := fun x => !isHoleA (f x)) (l := tl.reverse)); rw [List.reverse_append, List.reverse_reverse] at h; exact h.symm
          have htail_eq : ((tl.map f).reverse.takeWhile (!isHoleA ·)).reverse = tailA.map f := by have tw : ∀ (xs : List CAtom), (xs.map f).takeWhile (!isHoleA ·) = (xs.takeWhile (fun x => !isHoleA (f x))).map f := fun xs => (by induction xs with | nil => rfl | cons x _ ihx => simp only [List.map_cons, List.takeWhile]; cases (!isHoleA (f x)) <;> simp [ihx]); rw [← List.map_reverse, tw, List.map_reverse]
          have htail_sub : ∀ x ∈ tailA, x ∈ tl := fun x hx => by rw [hsplit]; exact List.mem_append_right _ hx
          rw [htail_eq]; refine ⟨⟨by simp, fun s hs => by simp only [List.mem_append, List.mem_cons, ← List.map_reverse, List.mem_map] at hs; rcases hs with ⟨x, hx, rfl⟩ | rfl | ⟨x, hx, rfl⟩; exact (hf x (hpre x (List.mem_reverse.mp hx))).1; simp [NonEmptyA]; exact (hf x (htl x (htail_sub x hx))).1⟩, ?_⟩
          have heq1 : pre.reverse ++ hd :: tl = pre.reverse ++ midA ++ tailA := by rw [hsplit]; simp [midA, List.append_assoc]
          have hcl := ((mkCL pre.reverse (fun x hx => hpre x (List.mem_reverse.mp hx))).append (.cons (Cut0.hole (evalW_ok E midA).1) .nil)).append (mkCL tailA (fun x hx => htl x (htail_sub x hx)))
          simpa [evalW, heq1, List.map_append, ← List.map_reverse, evalAtom] using (Cut0.compM_list hcl).msteps_right (compM_splice (pre.reverse.map (evalAtom rev E.Aw)) (midA.map (evalAtom rev E.Aw)) (tailA.map (evalAtom rev E.Aw)) (by simp [midA]))
        · simp only [hany, Bool.false_eq_true, ↓reduceIte]; simpa [List.map_cons, hfh, List.reverse_cons, List.append_assoc] using ih (hd :: pre) (fun x hx => by simp at hx; rcases hx with rfl | hx; exact hhd; exact hpre x hx) htl (Or.inl (by simp))
      | _ => simp only [List.map_cons, hfh, collapseHoles.go]; simpa [List.map_cons, hfh, List.reverse_cons, List.append_assoc] using ih (hd :: pre) (fun x hx => by simp at hx; rcases hx with rfl | hx; exact hhd; exact hpre x hx) htl (Or.inl (by simp))
  simpa [collapseHoles] using aux w [] (fun _ h => by simp at h) hw.2 (Or.inr hw.1)

theorem cutAtom_sound {rev} (E : CompEnv rev) : ∀ d x, NonEmptyA x → NonEmptyA (cutAtom d x) ∧ Cut0 (evalAtom rev E.Aw x) (evalAtom rev E.Aw (cutAtom d x))
  | _, .a, _ => ⟨by simp [cutAtom, NonEmptyA], by simp only [cutAtom, evalAtom]; exact Cut0.of_eq E.hAw_li E.hAw_cl⟩
  | _, .b, _ => ⟨by simp [cutAtom, NonEmptyA], by simp only [cutAtom, evalAtom]; exact Cut0.of_eq (mIsLambdaI_Bm rev) (mRen_Bm rev _)⟩
  | _, .hole, _ => ⟨by simp [cutAtom, NonEmptyA], by simp only [cutAtom, evalAtom]; exact Cut0.of_eq rfl rfl⟩
  | 0, .box w, _ => ⟨by simp [cutAtom, NonEmptyA], by rw [cutAtom, evalAtom]; exact Cut0.hole (evalAtom_ok E (.box w)).1⟩
  | d + 1, .box w, hw => by simp only [NonEmptyA] at hw; obtain ⟨hne, hcut⟩ := collapseHoles_cut E (cutAtom d) (cutAtom_sound E d) hw; exact ⟨by simp only [cutAtom, NonEmptyA]; exact hne, by simp only [cutAtom, evalAtom]; exact Cut0.app (Cut0.of_eq (mIsLambdaI_Bm rev) (mRen_Bm rev _)) hcut⟩
theorem cutW_down {rev} (E : CompEnv rev) (d : Nat) {w : List CAtom} (hw : NonEmptyW w) : NonEmptyW (cutW d w) ∧ Down (evalW rev E.Aw w) (evalW rev E.Aw (cutW d w)) 0 := by
  have hcl : ∀ xs, (∀ x ∈ xs, NonEmptyA x) → CutList (xs.map (evalAtom rev E.Aw)) ((cutW d xs).map (evalAtom rev E.Aw)) := fun xs hxs => by induction xs with | nil => exact .nil | cons x _ ih => exact .cons (cutAtom_sound E d x (hxs x (by simp))).2 (ih (fun y hy => hxs y (by simp [hy])))
  exact ⟨⟨by simp [cutW, hw.1], fun s hs => by obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hs; exact (cutAtom_sound E d x (hw.2 x hx)).1⟩, (Cut0.compM_list (hcl w hw.2)).toDown⟩

theorem slice_down {rev} (E : CompEnv rev) (p v q : List CAtom) : Down (evalW rev E.Aw (p ++ v ++ q)) (evalW rev E.Aw v) 0 := by
  have hsub : ∀ (xs : List MTerm) (z : MTerm), MSubterm z (applyM xs z) := fun xs z => by induction xs with | nil => exact .here | cons _ _ ih => exact .appR ih
  have hcut : ∀ (xs : List MTerm) (z : MTerm), (∀ f ∈ xs, mIsLambdaI f ∧ mRen (fun _ => 0) f = f) → mIsLambdaI z → Cut0 (applyM xs z) (applyM xs (.var 0)) := fun xs z hxs hz => by induction xs with | nil => exact Cut0.hole hz | cons f _ ih => exact Cut0.app (Cut0.of_eq (hxs f (by simp)).1 (hxs f (by simp)).2) (ih (fun g hg => hxs g (by simp [hg])))
  have hli_app : ∀ (ws : List CAtom) (z : MTerm), mIsLambdaI z → mIsLambdaI (applyM (ws.map (evalAtom rev E.Aw)) z) := fun ws z hz => by induction ws with | nil => exact hz | cons s _ ih => unfold mIsLambdaI; simp only [List.map_cons, applyM, List.foldr, erase, isLambdaI, Bool.and_eq_true]; exact ⟨(evalAtom_ok E s).1, ih⟩
  intro n hn; have hli0 : mIsLambdaI (.app (evalW rev E.Aw (p ++ v ++ q)) (.var 0)) := (by unfold mIsLambdaI; simp only [erase, isLambdaI, Bool.and_eq_true]; exact ⟨(evalW_ok E _).1, trivial⟩)
  obtain ⟨k0, _, hmnf0, _⟩ := (Sim.of_msteps (app_compM ((p ++ v ++ q).map (evalAtom rev E.Aw)) (.var 0))).sound hli0 (hn.app_var 0)
  have h1 : HasMNF (applyM ((p ++ v ++ q).map (evalAtom rev E.Aw)) (.var 0)) n := ((hn.app_var 0).unique hli0 (by obtain ⟨vf, pvf, nvf, cvf⟩ := hmnf0; exact ⟨vf, (app_compM _ _).trans pvf, nvf, cvf⟩)) ▸ hmnf0
  rw [List.map_append, List.map_append, applyM_append, applyM_append] at h1
  obtain ⟨k1, hk1, hmnf1⟩ := h1.subterm (by rw [← applyM_append, ← applyM_append, ← List.map_append, ← List.map_append]; exact hli_app _ _ rfl) (hsub _ _)
  obtain ⟨k2, hk2, hmnf2⟩ := (hcut (v.map (evalAtom rev E.Aw)) (applyM (q.map (evalAtom rev E.Aw)) (.var 0)) (fun f hf => by obtain ⟨s, _, rfl⟩ := List.mem_map.mp hf; exact evalAtom_ok E s) (hli_app q _ rfl)).toDown k1 hmnf1
  have hmnf3 : HasMNF (.app (evalW rev E.Aw v) (.var 0)) k2 := by obtain ⟨vf, pvf, nvf, cvf⟩ := hmnf2; exact ⟨vf, (app_compM _ _).trans pvf, nvf, cvf⟩
  exact ⟨k2, by omega, hmnf3.of_app_var (evalW_ok E v).1 0⟩

def piecesSplit (emit : List CAtom → List (List CAtom)) : List CAtom → List CAtom → List (List CAtom) | [], cur => emit cur.reverse | .hole :: tl, cur => emit cur.reverse ++ piecesSplit emit tl [] | .b :: tl, [] => piecesSplit emit tl [] | s :: tl, cur => piecesSplit emit tl (s :: cur)
def piecesW : Nat → List CAtom → List (List CAtom) | 0, _ => [] | fuel + 1, w => piecesSplit (fun v => if v.length > 1 then [v] else match v with | [.box u] => piecesW fuel u | _ => []) w []
theorem piecesW_sound {rev} (E : CompEnv rev) : ∀ fuel w, NonEmptyW w → ∀ v ∈ piecesW fuel w, NonEmptyW v ∧ Down (evalW rev E.Aw w) (evalW rev E.Aw v) 0
  | 0, _, _, _, hv => by simp [piecesW] at hv
  | fuel + 1, w, hw, v, hv => by
    let emit := fun (u : List CAtom) => if u.length > 1 then [u] else match u with | [.box a] => piecesW fuel a | _ => []
    have hemit : ∀ p u q, w = p ++ u ++ q → v ∈ emit u → NonEmptyW v ∧ Down (evalW rev E.Aw w) (evalW rev E.Aw v) 0 := fun p u q heq hmem => by
      dsimp only [emit] at hmem; by_cases hl : u.length > 1
      · simp only [hl, ↓reduceIte, List.mem_singleton] at hmem; have hne : u ≠ [] := (by intro e; simp [e] at hl); rcases hmem with rfl; exact ⟨⟨hne, fun x hx => hw.2 x (by rw [heq]; simp [hx])⟩, heq ▸ slice_down E p v q⟩
      · simp only [hl, ↓reduceIte] at hmem; cases hu : u with | nil => simp [hu] at hmem | cons x xs => (cases xs with | cons _ _ => simp [hu] at hmem | nil => cases x with
          | box a =>
            simp only [hu] at hmem; have ha_ne : NonEmptyW a := by have h := hw.2 (.box a) (by rw [heq, hu]; simp); unfold NonEmptyA at h; exact h
            obtain ⟨hv_ne, hdv⟩ := piecesW_sound E fuel a ha_ne v hmem; have hd1 : Down (evalW rev E.Aw w) (evalW rev E.Aw [.box a]) 0 := heq ▸ hu ▸ slice_down E p [.box a] q
            have hd2 : Down (evalW rev E.Aw [.box a]) (evalW rev E.Aw a) 0 := fun n hn => by rw [show evalW rev E.Aw [.box a] = .app (Bm rev) (evalW rev E.Aw a) by simp [evalW, evalAtom, compM]] at hn; obtain ⟨k, hk, hmnf⟩ := hn.subterm (by simpa [evalAtom, evalW] using (evalAtom_ok E (.box a)).1) (.appR .here); exact ⟨k, by omega, hmnf⟩
            exact ⟨hv_ne, by simpa using (hd1.trans hd2).trans hdv⟩
          | _ => simp [hu] at hmem)
    have hsplit : ∀ rest pre cur, w = pre ++ cur.reverse ++ rest → v ∈ piecesSplit emit rest cur → NonEmptyW v ∧ Down (evalW rev E.Aw w) (evalW rev E.Aw v) 0 := fun rest => by
      induction rest with | nil => intro pre cur heq hmem; exact hemit pre cur.reverse [] heq hmem | cons s tl ih =>
        intro pre cur heq hmem; cases s with | hole => simp only [piecesSplit, List.mem_append] at hmem; rcases hmem with h1 | h2; exact hemit pre cur.reverse (.hole :: tl) heq h1; exact ih (pre ++ cur.reverse ++ [.hole]) [] (by simpa [List.append_assoc] using heq) h2 | b => (cases cur with | nil => exact ih (pre ++ [.b]) [] (by simpa [List.append_assoc] using heq) hmem | cons c cs => exact ih pre (.b :: c :: cs) (by simpa [List.reverse_cons, List.append_assoc] using heq) hmem) | _ => exact ih pre (_ :: cur) (by simpa [List.reverse_cons, List.append_assoc] using heq) hmem
    exact hsplit w [] [] rfl hv

theorem seed_down {rev} (E : CompEnv rev) : NonEmptyW (exampleW rev) ∧ Down (.app E.Am E.Am) (evalW rev E.Aw (exampleW rev)) 0 := by
  let d := doubleW rev [.a]; let e := doubleW rev d; let H := compM [E.Am, Bm rev]
  have hd_ne : NonEmptyW d := nonEmptyW_doubleW rev ⟨by simp, fun _ h => by simp at h; subst h; simp [NonEmptyA]⟩
  have he_ne : NonEmptyW e := nonEmptyW_doubleW rev hd_ne
  have heb_ne : NonEmptyW (e ++ [.b]) := ⟨by simp [he_ne.1], fun z hz => by simp at hz; rcases hz with hz | rfl; exact he_ne.2 z hz; simp [NonEmptyA]⟩
  have hact_some : ∀ ws, (∀ s ∈ ws, s ≠ .hole) → ∀ x, ∃ y, actW rev ws x = some y := fun ws hws x => by induction ws with | nil => exact ⟨x, rfl⟩ | cons s r ih => obtain ⟨x1, hx1⟩ := ih (fun z hz => hws z (by simp [hz])); cases hs : s with | hole => exact False.elim (hws .hole (by simp [hs]) rfl) | a => exact ⟨doubleW rev [.box x1], by simp [actW, hx1, actAtom]⟩ | b => exact ⟨[.box x1], by simp [actW, hx1, actAtom]⟩ | box u => exact ⟨if rev then x1 ++ u else u ++ x1, by simp [actW, hx1, actAtom]⟩
  have he_nh : ∀ s ∈ e, s ≠ .hole := noHole_doubleW rev (noHole_doubleW rev (fun s hs => by simp at hs; subst hs; exact CAtom.noConfusion))
  obtain ⟨e1, he1⟩ := hact_some e he_nh (e ++ [.b]); obtain ⟨ex, hex⟩ := hact_some e he_nh e1; have hExEq : exampleW rev = ex := (by simp [exampleW, d, e, he1, hex])
  obtain ⟨he1_ne, hsim1⟩ := actW_sim E he_ne heb_ne he1; obtain ⟨hex_ne, hsim2⟩ := actW_sim E he_ne he1_ne hex; refine ⟨hExEq ▸ hex_ne, ?_⟩
  have hH_li : mIsLambdaI H := mIsLambdaI_compM (fun f hf => by simp at hf; rcases hf with rfl | rfl; exact E.hAm_li; exact mIsLambdaI_Bm rev)
  have hHB : MSteps (compM [H, Bm rev]) E.Aw := (show MSteps (.app (mLift0 H) (.app (mLift0 (Bm rev)) (.var 0))) (.app (mLift0 E.Am) (.app (mLift0 (Bm rev)) (.app (mLift0 (Bm rev)) (.var 0)))) from by change MSteps (.app (mRen Nat.succ (compM [E.Am, Bm rev])) _) _; rw [mRen_compM]; exact app_compM _ _).lam
  have hHA : Sim (.app H E.Aw) (evalW rev E.Aw d) 1 := by have ds := E.double_sim (by simp : [E.Aw] ≠ []) (fun f hf => by simp at hf; subst hf; exact E.hAw_li); rw [show evalW rev E.Aw d = _ from evalW_doubleW rev E.Aw [.a]]; simpa [H, evalAtom, compM] using (Sim.of_msteps (app_compM [E.Am, Bm rev] E.Aw)).trans ds
  have hHd : Sim (.app H (evalW rev E.Aw d)) (evalW rev E.Aw e) 1 := by have ds := E.double_sim (by intro h; exact hd_ne.1 (List.map_eq_nil_iff.mp h) : d.map (evalAtom rev E.Aw) ≠ []) (fun f hf => by obtain ⟨s, _, rfl⟩ := List.mem_map.mp hf; exact (evalAtom_ok E s).1); rw [show evalW rev E.Aw e = _ from evalW_doubleW rev E.Aw d]; simpa [evalAtom, evalW] using (Sim.of_msteps (app_compM [E.Am, Bm rev] (evalW rev E.Aw d))).trans ds
  have hAmH : Sim (.app E.Am H) (evalW rev E.Aw e) 3 := by simpa using (E.am_step hH_li).trans ((((Sim.of_msteps hHB).appR hH_li).trans hHA).appR hH_li |>.trans hHd)
  have heB : MSteps (compM [evalW rev E.Aw e, Bm rev]) (evalW rev E.Aw (e ++ [.b])) := by
    have p : MSteps (.app (mLift0 (evalW rev E.Aw e)) (.app (mLift0 (Bm rev)) (.var 0))) (applyM ((e.map (evalAtom rev E.Aw)).map mLift0) (.app (mLift0 (Bm rev)) (.var 0))) := by change MSteps (.app (mRen Nat.succ (compM _)) _) _; rw [mRen_compM]; exact app_compM _ _
    have eqw : MTerm.lam (applyM ((e.map (evalAtom rev E.Aw)).map mLift0) (.app (mLift0 (Bm rev)) (.var 0))) = evalW rev E.Aw (e ++ [.b]) := by rw [applyM_map_lift]; simp only [evalW, List.map_append, List.map_cons, List.map_nil, evalAtom]; cases he : e with | nil => exact False.elim (he_ne.1 he) | cons _ sr => cases sr <;> simp [compM, List.foldr_append]
    exact eqw ▸ p.lam
  have hAme : Sim (.app E.Am (evalW rev E.Aw e)) (evalW rev E.Aw ex) (1 + (countA e + countA e)) := by have hli := (evalW_ok E e).1; simpa [Nat.add_assoc] using (E.am_step hli).trans ((((Sim.of_msteps heB).appR hli).trans hsim1).appR hli |>.trans hsim2)
  have hAA := (E.am_step E.hAm_li).trans ((hAmH.appR E.hAm_li).trans hAme)
  intro n hn; rw [hExEq]; obtain ⟨k, _, hmnf, _⟩ := hAA.sound (by unfold mIsLambdaI; simp only [erase, isLambdaI, Bool.and_eq_true]; exact ⟨E.hAm_li, E.hAm_li⟩) hn; exact ⟨k, by omega, hmnf⟩

def checkCompLoop (rev : Bool) (depth start : Nat) (path : List Nat) : Bool :=
  let rec go (idx : Nat) (rem : List Nat) (cur : List CAtom) (tgt : Option (List CAtom)) (marks : Nat) : Bool :=
    let (tgt1, m1) := if idx == start then (some cur, 0) else (tgt, marks)
    match rem with | [] => (match tgt1 with | some tw => 0 < m1 && CAtom.eqbList cur tw | none => false) | ch :: rest => match actW rev cur [.hole] with | none => false | some raw => match (piecesW 16 raw)[ch]? with | none => false | some v => go (idx + 1) rest (cutW depth v) tgt1 (m1 + countA cur)
  go 0 path (exampleW rev) none 0

theorem checkCompLoop_sound {rev} (E : CompEnv rev) {depth start path} (h : checkCompLoop rev depth start path = true) : ¬ HasNormalForm (.app (.lam E.body) (.lam E.body)) := by
  have hgo : ∀ rem idx cur tgt marks, NonEmptyW cur → Down (.app E.Am E.Am) (evalW rev E.Aw cur) 0 → (∀ tw, tgt = some tw → Down (evalW rev E.Aw tw) (evalW rev E.Aw cur) marks) → checkCompLoop.go rev depth start idx rem cur tgt marks = true → ¬ HasNormalForm (.app (.lam E.body) (.lam E.body)) := fun rem => by
    induction rem with
    | nil =>
      intro idx cur tgt marks _ hreach htgt hok; unfold checkCompLoop.go at hok
      have hfin : ∃ tw m1, 0 < m1 ∧ cur = tw ∧ Down (evalW rev E.Aw tw) (evalW rev E.Aw cur) m1 := by by_cases hs : idx == start; simp [hs] at hok; simp only [hs, Bool.false_eq_true, ↓reduceIte] at hok; cases tgt with | none => contradiction | some tw => simp only [Bool.and_eq_true, decide_eq_true_eq] at hok; exact ⟨tw, marks, hok.1, CAtom.eqbList_eq hok.2, htgt tw rfl⟩
      obtain ⟨tw, m1, hpos, rfl, hcyc⟩ := hfin; intro hnf
      have hliAA : mIsLambdaI (.app E.Am E.Am) := by unfold mIsLambdaI; simp only [erase, isLambdaI, Bool.and_eq_true]; exact ⟨E.hAm_li, E.hAm_li⟩
      obtain ⟨v0, pv0, nv0⟩ := (mterm_sn (lambdaI_sn hliAA (by simpa [erase, CompEnv.Am, erase_ofTerm] using hnf))).exists_nf
      obtain ⟨k0, _, hk0⟩ := hreach (mCount v0) ⟨v0, pv0, nv0, rfl⟩; obtain ⟨k1, hk1, hk1_mnf⟩ := hcyc k0 hk0; have := hk0.unique (evalW_ok E cur).1 hk1_mnf; omega
    | cons ch rest ih =>
      intro idx cur tgt marks hne hreach htgt hok; unfold checkCompLoop.go at hok
      cases hact : actW rev cur [.hole] with | none => simp [hact] at hok | some raw =>
        simp only [hact] at hok; cases hpc : (piecesW 16 raw)[ch]? with | none => simp [hpc] at hok | some v =>
          simp only [hpc] at hok; obtain ⟨hraw_ne, hsim⟩ := actW_sim E hne ⟨by simp, fun _ h => by simp at h; subst h; simp [NonEmptyA]⟩ hact
          obtain ⟨hv_ne, hdv⟩ := piecesW_sound E 16 raw hraw_ne v (List.mem_of_getElem? hpc); obtain ⟨hnxt_ne, hdcut⟩ := cutW_down E depth hv_ne
          have hstep : Down (evalW rev E.Aw cur) (evalW rev E.Aw (cutW depth v)) (countA cur) := fun n hn => by
            have hli : mIsLambdaI (.app (evalW rev E.Aw cur) (evalW rev E.Aw [.hole])) := (by rw [show evalW rev E.Aw [.hole] = .var 0 by simp [evalW, evalAtom, compM]]; unfold mIsLambdaI; simp only [erase, isLambdaI, Bool.and_eq_true]; exact ⟨(evalW_ok E cur).1, trivial⟩)
            obtain ⟨k1, hk1, h1, _⟩ := hsim.sound hli (by simpa [evalW, evalAtom, compM] using hn.app_var 0); obtain ⟨k2, hk2, h2⟩ := hdv k1 h1; obtain ⟨k3, hk3, h3⟩ := hdcut k2 h2; exact ⟨k3, by omega, h3⟩
          have hreach' : Down (.app E.Am E.Am) (evalW rev E.Aw (cutW depth v)) 0 := fun n hn => by obtain ⟨k1, _, h1⟩ := hreach n hn; obtain ⟨k2, _, h2⟩ := hstep k1 h1; exact ⟨k2, by omega, h2⟩
          by_cases hs : idx == start
          · simp only [hs, ↓reduceIte] at hok; exact ih (idx + 1) (cutW depth v) (some cur) (0 + countA cur) hnxt_ne hreach' (fun tw htw => by cases htw; simpa using hstep) hok
          · simp only [hs, Bool.false_eq_true, ↓reduceIte] at hok; exact ih (idx + 1) (cutW depth v) tgt (marks + countA cur) hnxt_ne hreach' (fun tw htw => (htgt tw htw).trans hstep) hok
  obtain ⟨hne, hseed⟩ := seed_down E; exact hgo path 0 (exampleW rev) none 0 hne hseed (fun _ h => by contradiction) h

def verifyTauComp (t : Term) (pre : List Limb.Verify.Path) (site : Limb.Verify.Path) (rev : Bool) (lawSteps : List Limb.Verify.Path) (depth start : Nat) (path : List Nat) : Bool :=
  if isLambdaI t then match Limb.Verify.walk t pre with | none => false | some ⟨u, _⟩ => match selectSub u site with | some ⟨.app (.lam b) (.lam b2), _⟩ => if b == b2 && inScope 0 (.lam b) then match Limb.Verify.walk b lawSteps with | some ⟨v, _⟩ => (v == lawTarget rev) && checkCompLoop rev depth start path | none => false else false | _ => false else false

theorem verifyTauComp_sound {t pre site rev lawSteps depth start path} (h : verifyTauComp t pre site rev lawSteps depth start path = true) : ¬ HasNormalForm t := by
  unfold verifyTauComp at h; split at h
  · rename_i ht; split at h; · contradiction
    rename_i u hp _; split at h
    · rename_i b b2 hsub _; split at h
      · rename_i hcond; simp only [Bool.and_eq_true, beq_iff_eq] at hcond; obtain ⟨rfl, hcl⟩ := hcond
        split at h
        · rename_i v hlaw _; simp only [Bool.and_eq_true, beq_iff_eq] at h
          have hsub_li : ∀ {x y}, Subterm x y → isLambdaI y = true → isLambdaI x = true := by intro x y sub; induction sub with | here => exact id | body _ ih => intro h; simp only [isLambdaI, Bool.and_eq_true] at h; exact ih h.2 | left _ ih => intro h; simp only [isLambdaI, Bool.and_eq_true] at h; exact ih h.1 | right _ ih => intro h; simp only [isLambdaI, Bool.and_eq_true] at h; exact ih h.2
          have hF_li : isLambdaI (.lam b) = true := by have h1 := hsub_li hsub (isLambdaI_steps ht hp); simp only [isLambdaI, Bool.and_eq_true] at h1; exact Bool.and_eq_true_iff.mpr h1.1
          have hdiv := checkCompLoop_sound (⟨b, hF_li, hcl, h.1 ▸ hlaw⟩ : CompEnv rev) h.2
          have nf_ex : ∀ x, SN x → HasNormalForm x := fun x hx => by induction hx with | intro x _ ih => by_cases ex : ∃ y, Beta x y; obtain ⟨y, hy⟩ := ex; obtain ⟨z, pz, nz⟩ := ih y hy; exact ⟨z, .next hy pz, nz⟩; exact ⟨x, .refl, ex⟩
          exact lambdaI_subterm_wrap_div ht hp hsub (fun hsn => hdiv (nf_ex _ hsn))
        · contradiction
      · contradiction
    · contradiction
  · contradiction

def parseNatCsv (s : String) : Option (List Nat) := if s == "-" then some [] else (s.splitOn ",").mapM String.toNat?
/-- Decidable BLC verifier for `BTM C <bits> <pre> <site> <rev|fwd> <law> <depth> <start> <path>`. -/
def verifyBlcTauMarks (bits : String) (mode : String) (args : List String) : Bool :=
  match parseBlc bits, mode, args with
  | some t, "C", [preS, siteS, dirS, lawS, depthS, startS, pathS] =>
    match parseSteps preS, Limb.Verify.parsePath siteS, parseSteps lawS, depthS.toNat?, startS.toNat?, parseNatCsv pathS with
    | some pre, some site, some law, some d, some st, some path => if dirS == "rev" then verifyTauComp t pre site true law d st path else if dirS == "fwd" then verifyTauComp t pre site false law d st path else false
    | _, _, _, _, _, _ => false
  | _, _, _ => false

theorem verifyBlcTauMarks_sound {bits mode args} (h : verifyBlcTauMarks bits mode args = true) : ∃ t, parseBlc bits = some t ∧ ¬ HasNormalForm t := by
  unfold verifyBlcTauMarks at h; split at h
  · rename_i t preS siteS dirS lawS depthS startS pathS hp; split at h
    · rename_i pre site law d st path _ _ _ _ _ _; split at h
      · exact ⟨t, hp, verifyTauComp_sound h⟩
      · split at h
        · exact ⟨t, hp, verifyTauComp_sound h⟩
        · contradiction
    · contradiction
  · contradiction

-- Positive check: BLC 44 Row 12 (LID 262326393)
#guard
  let r12Path := "0,0,0,0,0,0,1,0,0,0,0,0,0,1,0,0,0,0,1,0,0,0,0,3,0,1,1,0,0,0,0,1,0,1,0,0,0,0,1,0,0,0,0,0,1,0,0,0,0,1,0,1,0,0,0,0,1,0,0,0,0,0,1,0,0,0,0,1,0,0,0"
  verifyBlcTauMarks "01000110100001100110000111000000111001111010" "C" ["r", "r", "rev", "-", "8", "53", r12Path] == true
-- Negative checks: normalizers (`I`, `c2 c2`) + previous false-hit terms (BLC 45 Row 50 & LID 579602745) + bad path
#guard
  let r12Path := "0,0,0,0,0,0,1,0,0,0,0,0,0,1,0,0,0,0,1,0,0,0,0,3,0,1,1,0,0,0,0,1,0,1,0,0,0,0,1,0,0,0,0,0,1,0,0,0,0,1,0,1,0,0,0,0,1,0,0,0,0,0,1,0,0,0,0,1,0,0,0"
  verifyBlcTauMarks "0010" "C" ["-", "r", "rev", "-", "8", "53", r12Path] == false &&
  verifyBlcTauMarks "0100000111001110100000011100111010" "C" ["-", "r", "rev", "-", "8", "53", r12Path] == false &&
  verifyBlcTauMarks "010001101000011000010111000000111001111010110" "C" ["r", "r", "rev", "-", "8", "53", r12Path] == false &&
  verifyBlcTauMarks "01000110100001100000000101111010011101110" "C" ["r", "r", "rev", "-", "8", "53", r12Path] == false &&
  verifyBlcTauMarks "01000110100001100110000111000000111001111010" "C" ["r", "r", "rev", "-", "8", "53", "0,0"] == false

end Limb.Theory.TauMarks
