import Theory.IndexedMarks
import Theory.Towers2
/-!
Relay (`IdRates`, tag `L`) and Delay-Rate (`DelayRates`, tag `D`) Safe Marking Theories:
- Part 1 (`IdRates`, tag `L`): 8-rule `SafeB`/`PreSafeB` marking algebra (`IMark := z | bad | idW k | c r k`)
  using `IndexedMarks.noNormalFormB` + symbolic evaluator `evalIdR` closing all 4 43-bit `Relay` holdouts.
- Part 2 (`DelayRates`, tag `D`): `SafeB`/`PreSafeB` guarded rate algebra (`dGuard rate s k := s == 0 || rate ≤ 2*s + k`)
  + symbolic evaluator `evalDelayR` closing 44-bit `delay_rates`.
- Unified `verifyRelayTerm`, `checkLine`, `verifyBlcRelayLine`, `verifyBlcRelayLine_sound`, strict `audit`,
  and compile-time `#guard` checks on all 4 43b relays, 44b `delay_rates`, and normalizers.
Zero `sorry`, zero `axiom`, zero `partial`, zero warnings, standard Lean axioms only.
-/
namespace Limb.Theory.Relay
open Limb.Trap Limb.Trap.Term Limb.Verify Limb.Recurrence Limb.Theory.Schemes
open Limb.Theory.Rates (C C_pos C_inj stripLams stripLams_bad stripExtra)
open Limb.Theory.CounterMarks (RLin)
open Limb.Theory.IndexedMarks (SafeB PreSafeB MarkedB noNormalFormB PreU subConst)
open Limb.Theory.Towers2 (firstSome firstSome_mem)

theorem rlin_eval_scale2 (ρ : Nat → Nat) (r : RLin) : (RLin.scale2 r).eval ρ = 2 * r.eval ρ := by
  cases r with | mk c vs => simp [RLin.scale2, RLin.eval, List.map_append, List.sum_append]; omega

-- ============================================================================
-- Part 1 (`Tag L`): `IdRates` 8-Rule Identity-Aware Safe Marking Algebra
-- ============================================================================
inductive IMark where | z | bad | idW (k : Nat) | c (r k : Nat) deriving DecidableEq
def iEnc : IMark → Nat | .z => 0 | .bad => 1 | .idW k => 2 * k + 2 | .c r k => 2 * C r k + 1
theorem iEnc_inj {a b : IMark} (h : iEnc a = iEnc b) : a = b := by
  cases a <;> cases b <;> simp only [iEnc] at h <;> try first | rfl | omega
  · rename_i r k; have := C_pos r k; omega
  · congr 1; omega
  · rename_i r k; have := C_pos r k; omega
  · rename_i r1 k1 r2 k2; obtain ⟨rfl, rfl⟩ := C_inj (show C r1 k1 = C r2 k2 by omega); rfl
theorem iEnc_ne_zero {m : IMark} (h : m ≠ .z) : iEnc m ≠ 0 := by cases m <;> simp [iEnc] at h ⊢
def cDrop (rate s k : Nat) : IMark := if k == 0 then .bad else if rate ≤ k then .c s (k - rate) else .idW 0
theorem cDrop_ne_z (rate s k : Nat) : cDrop rate s k ≠ .z := by
  unfold cDrop; split; intro h; cases h; split <;> intro h <;> cases h
inductive IdRule : Rule where
  | base : IdRule (iEnc .bad) (some (iEnc .z)) (iEnc .bad)
  | absorb : IdRule (iEnc .bad) none (iEnc .bad)
  | idApp (m : IMark) (hm : m ≠ .z) : IdRule (iEnc (.idW 0)) (some (iEnc m)) (iEnc m)
  | idUnwrap (k : Nat) : IdRule (iEnc (.idW (k + 1))) none (iEnc (.idW k))
  | cUnwrap (r k : Nat) : IdRule (iEnc (.c r (k + 1))) none (iEnc (.c r k))
  | cCallBad (r : Nat) : IdRule (iEnc (.c (r + 1) 0)) (some (iEnc .bad)) (iEnc .bad)
  | cCallId (r k : Nat) (h : r = 0 → k = 0) :
      IdRule (iEnc (.c r 0)) (some (iEnc (.idW k))) (iEnc (if r == 1 && k == 0 then .c 0 0 else .idW (k - r)))
  | cCallC (r s k : Nat) : IdRule (iEnc (.c (r + 1) 0)) (some (iEnc (.c (s + 2) k))) (iEnc (cDrop (r + 1) (s + 2) k))
def PreId (m1 m2 : Nat) : Prop := m1 = m2 ∨ (m1 = iEnc .bad ∧ m2 ≠ 0)
theorem safeB_Id : SafeB IdRule (· = iEnc .bad) where
  no_zero := by decide
  zero := by intro _ _ h; generalize he : (0 : Nat) = z at h; cases h <;> simp [iEnc] at he
  step_bad := fun _ hb => by subst hb; exact ⟨some 0, iEnc .bad, .base, (fun _ hx => Option.some.inj hx.symm), rfl⟩
theorem preSafeB_Id : PreSafeB IdRule PreId (· = iEnc .bad) where
  refl _ := Or.inl rfl
  zero_l _ h := by rcases h with rfl | ⟨_, h0⟩; rfl; exact absurd rfl h0
  zero_r _ h := by rcases h with rfl | ⟨h1, _⟩; rfl; simp [iEnc] at h1
  bad_down _ _ h hb := by rcases h with rfl | ⟨rfl, _⟩; exact hb; rfl
  compat m1 m2 a b hp hr := by
    rcases hp with rfl | ⟨rfl, _⟩
    · exact ⟨a, b, hr, (fun x hx => ⟨x, hx, Or.inl rfl⟩), Or.inl rfl⟩
    · have hb0 : b ≠ 0 := by cases hr with
        | idApp _ hm => exact iEnc_ne_zero hm
        | cCallId _ _ _ => split <;> exact iEnc_ne_zero (by intro h; cases h)
        | cCallC _ _ _ => exact iEnc_ne_zero (cDrop_ne_z _ _ _)
        | _ => exact iEnc_ne_zero (by intro h; cases h)
      exact ⟨none, iEnc .bad, .absorb, (fun _ hx => by cases hx), Or.inr ⟨rfl, hb0⟩⟩
abbrev IM := MarkedB IdRule PreId
theorem imWeak {Γ1 Γ2 t m} (h : IM Γ1 t m) (hs : ∀ i x, Γ1 i x → Γ2 i x) : IM Γ2 t m := by
  induction h generalizing Γ2 with
  | ref hx => exact .ref (hs _ _ hx) | ap _ r _ ihf iha => exact .ap (ihf hs) r (fun j hj => iha j hj hs)
  | abs nz _ ih => exact .abs nz fun a b r => ih a b r fun i x hx => by cases i with | zero => exact hx | succ i => exact hs i x hx
  | sub _ hp ih => exact .sub (ih hs) hp
theorem imSubBad {Γ t m} (h : IM Γ t (iEnc .bad)) (hne : m ≠ .z) : IM Γ t (iEnc m) := .sub h (Or.inr ⟨rfl, iEnc_ne_zero hne⟩)
theorem imQuiet {Γ t} (h : IM (push Γ none) t (iEnc .bad)) : IM Γ (lam t) (iEnc .bad) := by
  apply MarkedB.abs (by decide); intro a b hr; generalize he : iEnc .bad = z at hr
  cases hr with | base | absorb => exact imWeak h (fun i x hx => by cases i with | zero => cases hx | succ i => exact hx) | _ => cases iEnc_inj he
theorem imIdWrap {Γ t k} (h : IM (push Γ none) t (iEnc (.idW k))) : IM Γ (lam t) (iEnc (.idW (k + 1))) := by
  apply MarkedB.abs (iEnc_ne_zero (by intro h; cases h)); intro a b hr; generalize he : iEnc (.idW (k + 1)) = z at hr
  cases hr with | idUnwrap _ => cases Nat.succ.inj (IMark.idW.inj (iEnc_inj he)); exact h | _ => cases iEnc_inj he
theorem imCWrap {Γ t r k} (h : IM (push Γ none) t (iEnc (.c r k))) : IM Γ (lam t) (iEnc (.c r (k + 1))) := by
  apply MarkedB.abs (iEnc_ne_zero (by intro h; cases h)); intro a b hr; generalize he : iEnc (.c r (k + 1)) = z at hr
  cases hr with | cUnwrap _ _ => obtain ⟨rfl, hk⟩ := IMark.c.inj (iEnc_inj he); cases Nat.succ.inj hk; exact h | _ => cases iEnc_inj he
theorem imId0Lam {Γ t} (h : ∀ m, m ≠ .z → IM (push Γ (some (iEnc m))) t (iEnc m)) : IM Γ (lam t) (iEnc (.idW 0)) := by
  apply MarkedB.abs (iEnc_ne_zero (by intro h; cases h)); intro a b hr; generalize he : iEnc (.idW 0) = z at hr
  cases hr with | idApp m hm => exact h m hm | _ => cases iEnc_inj he
theorem imC0Lam {Γ t} (h : IM (push Γ (some (iEnc (.idW 0)))) t (iEnc (.idW 0))) : IM Γ (lam t) (iEnc (.c 0 0)) := by
  apply MarkedB.abs (iEnc_ne_zero (by intro h; cases h)); intro a b hr; generalize he : iEnc (.c 0 0) = z at hr
  cases hr with | cCallId _ _ hk => obtain ⟨rfl, _⟩ := IMark.c.inj (iEnc_inj he); obtain rfl := hk rfl; exact h | _ => cases iEnc_inj he
theorem imCFuncLam {Γ t r} (hb : IM (push Γ (some (iEnc .bad))) t (iEnc .bad))
    (hi : ∀ k, IM (push Γ (some (iEnc (.idW k)))) t (iEnc (if r + 1 == 1 && k == 0 then .c 0 0 else .idW (k - (r + 1)))))
    (hc : ∀ s k, IM (push Γ (some (iEnc (.c (s + 2) k)))) t (iEnc (cDrop (r + 1) (s + 2) k))) :
    IM Γ (lam t) (iEnc (.c (r + 1) 0)) := by
  apply MarkedB.abs (iEnc_ne_zero (by intro h; cases h)); intro a b hr; generalize he : iEnc (.c (r + 1) 0) = z at hr
  cases hr with
  | cCallBad _ => exact hb | cCallId _ k _ => obtain ⟨rfl, _⟩ := IMark.c.inj (iEnc_inj he); exact hi k
  | cCallC _ s k => obtain ⟨er, _⟩ := IMark.c.inj (iEnc_inj he); cases Nat.succ.inj er; exact hc s k | _ => cases iEnc_inj he
def wrapM : IMark → IMark | .z => .z | .bad => .bad | .idW k => .idW (k + 1) | .c r k => .c r (k + 1)
def wrapMN : Nat → IMark → IMark | 0, m => m | p + 1, m => wrapM (wrapMN p m)
theorem wrapMN_ne_z (p : Nat) {m : IMark} (hm : m ≠ .z) : wrapMN p m ≠ .z := by
  induction p with | zero => exact hm | succ p ih => cases hw : wrapMN p m with | z => exact absurd hw ih | bad | idW _ | c _ _ => simp [wrapMN, hw, wrapM]
theorem imWrapM' {Γ t m} (hm : m ≠ .z) (h : IM (push Γ none) t (iEnc m)) : IM Γ (lam t) (iEnc (wrapM m)) := by
  cases m with | z => exact absurd rfl hm | bad => exact imQuiet h | idW _ => exact imIdWrap h | c _ _ => exact imCWrap h
theorem imUnwrapM {Γ f a m} (hm : m ≠ .z) (hf : IM Γ f (iEnc (wrapM m))) : IM Γ (app f a) (iEnc m) := by
  cases m with | z => exact absurd rfl hm | bad => exact .ap hf .absorb (fun _ h => by cases h) | idW k => exact .ap hf (.idUnwrap k) (fun _ h => by cases h) | c r k => exact .ap hf (.cUnwrap r k) (fun _ h => by cases h)
inductive IVal where | bad | idW (k : Nat) | c0 | c (r : RLin) (k : Nat) deriving DecidableEq
def IVal.mark (ρ : Nat → Nat) : IVal → IMark | .bad => .bad | .idW k => .idW k | .c0 => .c 0 0 | .c r k => .c (r.eval ρ) k
def IVal.lt (lim : Nat) : IVal → Prop | .c r _ => ∀ x ∈ r.vs, x < lim | _ => True
theorem IVal.mark_ne_z (v : IVal) (ρ : Nat → Nat) : v.mark ρ ≠ .z := by cases v <;> intro h <;> cases h
theorem padEnv_ok {α : Type} {P : Nat → α → Prop} {d : Nat} {env : List (Option α)}
    (he : ∀ (i : Nat) (v : α), env[i]? = some (some v) → P (d + 1 + i) v) :
    ∀ (i : Nat) (v : α), (List.replicate (d + 1) none ++ env)[i]? = some (some v) → P i v := by
  intro i v hi; by_cases hlt : i < d + 1
  · rw [List.getElem?_append_left (by simp [hlt]), List.getElem?_replicate] at hi; simp [hlt] at hi
  · rw [List.getElem?_append_right (by simp; omega)] at hi; simp only [List.length_replicate] at hi
    have h1 := he (i - (d + 1)) v hi; rwa [show d + 1 + (i - (d + 1)) = i by omega] at h1
theorem padEnv_lt {α : Type} {P : α → Prop} {d : Nat} {env : List (Option α)}
    (he : ∀ (i : Nat) (v : α), env[i]? = some (some v) → P v) :
    ∀ (i : Nat) (v : α), (List.replicate (d + 1) none ++ env)[i]? = some (some v) → P v := by
  intro i v hi; by_cases hlt : i < d + 1
  · rw [List.getElem?_append_left (by simp [hlt]), List.getElem?_replicate] at hi; simp [hlt] at hi
  · rw [List.getElem?_append_right (by simp; omega)] at hi; simp only [List.length_replicate] at hi; exact he _ v hi

-- Pass A: `lam body : idW 0`
inductive IdMVal where | id0 | symM (p : Nat) deriving DecidableEq
def evalIdM (d : Nat) (env : List (Option IVal)) : Term → Option IdMVal
  | .var i => if i == d then some (.symM 0) else if i < d then none else match env[i - d - 1]? with | some (some (.idW 0)) => some .id0 | _ => none
  | .lam b => match evalIdM (d + 1) env b with | some (.symM p) => some (.symM (p + 1)) | _ => none
  | .app f a => match evalIdM d env f with | some .id0 => evalIdM d env a | some (.symM (p + 1)) => some (.symM p) | _ => none
theorem evalIdM_sound (d : Nat) (env : List (Option IVal)) (t : Term) (v : IdMVal) (h : evalIdM d env t = some v)
    (ρ : Nat → Nat) (m : IMark) (hm : m ≠ .z) (Γ : Env) (hd : Γ d (iEnc m))
    (he : ∀ (i : Nat) (iv : IVal), env[i]? = some (some iv) → Γ (d + 1 + i) (iEnc (iv.mark ρ))) :
    IM Γ t (iEnc (match v with | .id0 => .idW 0 | .symM p => wrapMN p m)) := by
  induction t generalizing d v Γ with
  | var i =>
    simp only [evalIdM] at h; split at h
    · rename_i eq; cases Option.some.inj h; exact .ref ((beq_iff_eq ..).mp eq ▸ hd)
    · (split at h <;> try (cases h; done)); rename_i hne _
      have eq : d + 1 + (i - d - 1) = i := by have : i ≠ d := fun e => hne ((beq_iff_eq ..).mpr e); omega
      cases hl : env[i - d - 1]? with | none => simp [hl] at h | some o => cases o with | none => simp [hl] at h | some iv =>
        cases iv with | idW k => (cases k with | zero => simp [hl] at h; subst h; exact .ref (eq ▸ he _ _ hl) | succ _ => simp [hl] at h) | _ => simp [hl] at h
  | lam b ih =>
    simp only [evalIdM] at h; cases hb : evalIdM (d + 1) env b with | none => simp [hb] at h | some bv => cases bv with
    | id0 => simp [hb] at h | symM p =>
      simp [hb] at h; subst h
      exact imWrapM' (wrapMN_ne_z p hm) (ih (d + 1) (.symM p) hb (push Γ none) hd fun i iv hi => by rw [show d + 1 + 1 + i = (d + 1 + i) + 1 by omega]; exact he i iv hi)
  | app f a il ir =>
    simp only [evalIdM] at h; cases hf : evalIdM d env f with | none => simp [hf] at h | some fv =>
      have mf := il d fv hf Γ hd he; cases fv with
      | id0 =>
        simp only [hf] at h; have ma := ir d v h Γ hd he
        have hne : (match v with | .id0 => IMark.idW 0 | .symM p => wrapMN p m) ≠ .z := by cases v with | id0 => intro hc; cases hc | symM p => exact wrapMN_ne_z p hm
        exact .ap mf (.idApp _ hne) (fun _ h' => by cases h'; exact ma)
      | symM p => cases p with | zero => simp [hf] at h | succ p' => simp [hf] at h; subst h; exact imUnwrapM (wrapMN_ne_z p' hm) mf

-- Pass B: `y : idW k` (all `k ≥ minK`)
inductive IdKVal where | fixed (v : IVal) | idSub (add : Nat) (sub : RLin) | idLe (sub : RLin) deriving DecidableEq
def IdKVal.Holds (ρ : Nat → Nat) (k : Nat) (Γ : Env) (t : Term) : IdKVal → Prop
  | .fixed v => IM Γ t (iEnc (v.mark ρ)) | .idSub add sub => IM Γ t (iEnc (.idW (k + add - sub.eval ρ)))
  | .idLe sub => ∃ m, (sub.eval ρ ≤ k → m = k - sub.eval ρ) ∧ (k < sub.eval ρ → m < sub.eval ρ) ∧ IM Γ t (iEnc (.idW m))
def idSubEq (v : Option IdKVal) (R : RLin) : Bool := match v with
  | some (.idSub add sub) => decide (add ≤ sub.c) && subConst sub add == R | _ => false
theorem idSubEq_holds {v R ρ k Γ t} (heq : idSubEq v R = true) (h : ∀ x, v = some x → x.Holds ρ k Γ t) :
    IM Γ t (iEnc (.idW (k - R.eval ρ))) := by
  cases v with | none => cases heq | some x => cases x with
  | idSub add sub =>
    simp only [idSubEq, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at heq
    obtain ⟨hle, rfl⟩ := heq; have hx := h _ rfl; simp only [IdKVal.Holds] at hx
    have he : k + add - sub.eval ρ = k - (subConst sub add).eval ρ := by
      cases sub with | mk c vs => simp [subConst, RLin.eval] at hle ⊢; omega
    rwa [he] at hx
  | _ => cases heq
def evalIdK (base : List (Option IVal) → Term → Option IVal) (minK d : Nat) (env : List (Option IVal)) : Term → Option IdKVal
  | .var i => if i == d then some (.idSub 0 (RLin.const 0)) else if i < d then none else match env[i - d - 1]? with | some (some v) => some (.fixed v) | _ => none
  | .lam b => match evalIdK base minK (d + 1) env b with
    | some (.idSub add sub) => if sub == RLin.const 0 then some (.idSub (add + 1) sub) else none
    | _ => (base (List.replicate (d + 1) none ++ env) (.lam b)).map .fixed
  | .app f a => match evalIdK base minK d env f with
    | some (.idSub add sub) =>
      if sub.vs == [] && sub.c < minK + add then some (.idSub add (RLin.add sub (RLin.const 1)))
      else match evalIdK base minK d env a with
        | some (.fixed (.idW 0)) => if add == 0 then some (.idSub 0 (RLin.add sub (RLin.const 1))) else none
        | some (.idSub add2 sub2) => match add with
          | add' + 1 => if add2 == 0 && sub2 == sub then some (.idSub add' sub)
            else if add' == 0 && add2 == 0 && sub2 == RLin.const 0 && 1 ≤ sub.c then some (.idLe sub) else none
          | 0 => none
        | _ => none
    | some (.fixed (.c r 0)) => match evalIdK base minK d env a with
      | some (.idSub add sub) =>
        if 2 ≤ r.c || (r == RLin.const 1 && sub.vs == [] && sub.c < minK + add) then some (.idSub add (RLin.add sub r)) else none
      | some (.idLe sub) => if 2 ≤ r.c && r == sub then some (.idSub 0 (RLin.add sub r)) else none
      | _ => none
    | _ => none
theorem evalIdK_sound {base : List (Option IVal) → Term → Option IVal} {nvid : Nat} {ρ : Nat → Nat}
    (hbase : ∀ env' u v, base env' u = some v → (∀ (i : Nat) (iv : IVal), env'[i]? = some (some iv) → iv.lt nvid) →
      ∀ Γ', (∀ (i : Nat) (iv : IVal), env'[i]? = some (some iv) → Γ' i (iEnc (iv.mark ρ))) → IM Γ' u (iEnc (v.mark ρ)))
    (minK d : Nat) (env : List (Option IVal)) (henvLt : ∀ (i : Nat) (iv : IVal), env[i]? = some (some iv) → iv.lt nvid)
    (t : Term) (v : IdKVal) (h : evalIdK base minK d env t = some v) (k : Nat) (hmin : minK ≤ k) (Γ : Env)
    (hd : Γ d (iEnc (.idW k))) (he : ∀ (i : Nat) (iv : IVal), env[i]? = some (some iv) → Γ (d + 1 + i) (iEnc (iv.mark ρ))) :
    v.Holds ρ k Γ t := by
  induction t generalizing d v Γ with
  | var i =>
    simp only [evalIdK] at h; split at h
    · rename_i eq; cases Option.some.inj h; simpa [IdKVal.Holds, RLin.const, RLin.eval] using MarkedB.ref ((beq_iff_eq ..).mp eq ▸ hd)
    · (split at h <;> try (cases h; done)); rename_i hne _
      have eq : d + 1 + (i - d - 1) = i := by have : i ≠ d := fun e => hne ((beq_iff_eq ..).mpr e); omega
      cases hl : env[i - d - 1]? with | none => simp [hl] at h | some o => cases o with | none => simp [hl] at h | some iv => simp [hl] at h; subst h; exact .ref (eq ▸ he _ _ hl)
  | lam b ih =>
    simp only [evalIdK] at h
    have hfb : (base (List.replicate (d + 1) none ++ env) (lam b)).map IdKVal.fixed = some v → v.Holds ρ k Γ (lam b) := fun hm => by
      cases hb0 : base (List.replicate (d + 1) none ++ env) (lam b) with | none => simp [hb0] at hm | some iv =>
        simp [hb0] at hm; subst hm; exact hbase _ _ _ hb0 (padEnv_lt henvLt) Γ (padEnv_ok (P := fun j (x : IVal) => Γ j (iEnc (x.mark ρ))) he)
    cases hb : evalIdK base minK (d + 1) env b with | none => simp only [hb] at h; exact hfb h | some bv => cases bv with
      | idSub add sub =>
        simp only [hb] at h; (split at h <;> try (cases h; done)); rename_i hs0; cases Option.some.inj h
        obtain rfl : sub = RLin.const 0 := (beq_iff_eq ..).mp hs0
        have subH := ih (d + 1) (.idSub add (RLin.const 0)) hb (push Γ none) hd fun i iv hi => by rw [show d + 1 + 1 + i = (d + 1 + i) + 1 by omega]; exact he i iv hi
        simpa [IdKVal.Holds, RLin.const, RLin.eval, Nat.add_assoc] using imIdWrap subH
      | _ => simp only [hb] at h; exact hfb h
  | app f a il ir =>
    simp only [evalIdK] at h; cases hf : evalIdK base minK d env f with | none => simp [hf] at h | some fv =>
      have mf := il d fv hf Γ hd he; simp only [hf] at h; cases fv with
      | idLe _ => cases h
      | idSub add sub =>
        dsimp only at h
        by_cases hpos : (sub.vs == [] && decide (sub.c < minK + add)) = true
        · simp only [hpos, ↓reduceIte] at h; cases Option.some.inj h
          simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hpos
          have hse : sub.eval ρ = sub.c := by cases sub with | mk c vs => simp [RLin.eval] at hpos ⊢; rw [hpos.1]; simp
          obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k + add - sub.eval ρ ≠ 0)
          simp only [IdKVal.Holds, hm] at mf
          have hm' : k + add - (RLin.add sub (RLin.const 1)).eval ρ = m := by rw [RLin.eval_add]; have h1 : (RLin.const 1).eval ρ = 1 := rfl; rw [h1]; omega
          rw [IdKVal.Holds, hm']; exact MarkedB.ap mf (.idUnwrap m) (fun _ h' => by cases h')
        · rw [ite_eq_right_iff.mpr (fun hc => absurd hc hpos)] at h
          cases ha : evalIdK base minK d env a with | none => simp [ha] at h | some av =>
            have ma := ir d av ha Γ hd he; simp only [ha] at h; cases av with
            | fixed iv => cases iv with
              | idW j => cases j with
                | succ _ => cases h
                | zero =>
                  simp only at h; (split at h <;> try (cases h; done)); rename_i ha0; cases Option.some.inj h; obtain rfl : add = 0 := (beq_iff_eq ..).mp ha0
                  simp only [IdKVal.Holds, Nat.add_zero] at mf
                  have h1 : (RLin.const 1).eval ρ = 1 := rfl
                  cases hm : k - sub.eval ρ with
                  | zero =>
                    rw [hm] at mf; rw [IdKVal.Holds, Nat.add_zero, RLin.eval_add, h1, show k - (sub.eval ρ + 1) = 0 by omega]
                    exact MarkedB.ap mf (.idApp (.idW 0) (by intro hc; cases hc)) (fun _ h' => by cases h'; exact ma)
                  | succ m =>
                    rw [hm] at mf; rw [IdKVal.Holds, Nat.add_zero, RLin.eval_add, h1, show k - (sub.eval ρ + 1) = m by omega]
                    exact MarkedB.ap mf (.idUnwrap m) (fun _ h' => by cases h')
              | _ => cases h
            | idSub add2 sub2 => cases add with | zero => cases h | succ add' =>
                dsimp only at h
                by_cases hc1 : (add2 == 0 && sub2 == sub) = true
                · simp only [hc1, ↓reduceIte] at h; cases Option.some.inj h
                  simp only [Bool.and_eq_true, beq_iff_eq] at hc1; obtain ⟨rfl, rfl⟩ := hc1; simp only [IdKVal.Holds] at mf ma ⊢
                  by_cases hle : sub2.eval ρ ≤ k + add'
                  · rw [show k + (add' + 1) - sub2.eval ρ = (k + add' - sub2.eval ρ) + 1 by omega] at mf; exact .ap mf (.idUnwrap _) (fun _ h' => by cases h')
                  · rw [show k + (add' + 1) - sub2.eval ρ = 0 by omega] at mf; rw [show k + 0 - sub2.eval ρ = 0 by omega] at ma; rw [show k + add' - sub2.eval ρ = 0 by omega]
                    exact .ap mf (.idApp (.idW 0) (by intro hc; cases hc)) (fun _ h' => by cases h'; exact ma)
                · rw [ite_eq_right_iff.mpr (fun hc => absurd hc hc1)] at h
                  (split at h <;> try (cases h; done)); rename_i hc2; cases Option.some.inj h
                  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc2; obtain ⟨⟨⟨rfl, rfl⟩, rfl⟩, _⟩ := hc2
                  simp only [IdKVal.Holds, Nat.zero_add, Nat.add_zero] at mf ma
                  have hz0 : (RLin.const 0).eval ρ = 0 := rfl; rw [hz0, Nat.sub_zero] at ma
                  by_cases hle : sub.eval ρ ≤ k
                  · rw [show k + 1 - sub.eval ρ = (k - sub.eval ρ) + 1 by omega] at mf
                    exact ⟨k - sub.eval ρ, (fun _ => rfl), (fun hlt => by omega), .ap mf (.idUnwrap _) (fun _ h' => by cases h')⟩
                  · rw [show k + 1 - sub.eval ρ = 0 by omega] at mf
                    exact ⟨k, (fun hle' => by omega), (fun _ => by omega), .ap mf (.idApp (.idW k) (by intro hc; cases hc)) (fun _ h' => by cases h'; exact ma)⟩
            | idLe _ => cases h
      | fixed iv => cases iv with
        | c r j => cases j with
          | succ _ => cases h
          | zero =>
            cases ha : evalIdK base minK d env a with | none => simp [ha] at h | some av =>
              have ma := ir d av ha Γ hd he; simp only [ha] at h; cases av with
              | fixed _ => cases h
              | idSub add sub =>
                dsimp only at h; (split at h <;> try (cases h; done)); rename_i hcond; cases Option.some.inj h
                simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hcond
                simp only [IdKVal.Holds, IVal.mark] at mf ma ⊢
                have hcall := MarkedB.ap mf (.cCallId (r.eval ρ) (k + add - sub.eval ρ) (fun hr0 => by
                  rcases hcond with hrc | ⟨⟨hr1, _⟩, _⟩
                  · cases r with | mk c vs => simp [RLin.eval] at hrc hr0; omega
                  · subst hr1; simp [RLin.const, RLin.eval] at hr0)) (fun _ h' => by cases h'; exact ma)
                have hno : (r.eval ρ == 1 && (k + add - sub.eval ρ == 0)) = false := by
                  rcases hcond with hrc | ⟨⟨hr1, hemp⟩, hlt⟩
                  · have h2 : 2 ≤ r.eval ρ := by cases r with | mk c vs => simp [RLin.eval] at hrc ⊢; omega
                    simp [show (r.eval ρ == 1) = false by simp; omega]
                  · subst hr1; have hse : sub.eval ρ = sub.c := by cases sub with | mk c vs => simp [RLin.eval] at hemp ⊢; rw [hemp]; simp
                    simp [show (k + add - sub.eval ρ == 0) = false by simp; omega]
                rw [hno] at hcall; simp only [Bool.false_eq_true, ↓reduceIte] at hcall
                simpa [RLin.eval_add, show k + add - sub.eval ρ - r.eval ρ = k + add - (sub.eval ρ + r.eval ρ) by omega] using hcall
              | idLe sub =>
                dsimp only at h; (split at h <;> try (cases h; done)); rename_i hcond; cases Option.some.inj h
                simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hcond; obtain ⟨hrc, rfl⟩ := hcond
                obtain ⟨m, hge, hlt, hm⟩ := ma; have hr2 : 2 ≤ r.eval ρ := by cases r with | mk c vs => simp [RLin.eval] at hrc ⊢; omega
                have hcall := MarkedB.ap mf (.cCallId (r.eval ρ) m (by omega)) (fun _ h' => by cases h'; exact hm)
                simp only [show (r.eval ρ == 1) = false by simp; omega, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hcall
                have heq : m - r.eval ρ = k + 0 - (r.eval ρ + r.eval ρ) := by by_cases hle : r.eval ρ ≤ k; rw [hge hle]; omega; have := hlt (by omega); omega
                simpa [IdKVal.Holds, RLin.eval_add, heq] using hcall
        | _ => cases h

-- Pass C: `y : c (s + 2) k` (all `s : Nat`, `k ≥ 1`)
inductive IdCVal where | fixed (v : IVal) | cSub (add : Nat) (sub : RLin) | cLe (sub : RLin) deriving DecidableEq
def IdCVal.Holds (ρ : Nat → Nat) (s k : Nat) (Γ : Env) (t : Term) : IdCVal → Prop
  | .fixed v => IM Γ t (iEnc (v.mark ρ)) | .cSub add sub => IM Γ t (iEnc (cDrop (sub.eval ρ) (s + 2) (k + add)))
  | .cLe sub => (sub.eval ρ ≤ k → IM Γ t (iEnc (.c (s + 2) (k - sub.eval ρ)))) ∧
      (k < sub.eval ρ → IM Γ t (iEnc (.idW 0)) ∨ ∃ m, m < sub.eval ρ ∧ IM Γ t (iEnc (.c (s + 2) m)))
def evalIdC (base : List (Option IVal) → Term → Option IVal) (d : Nat) (env : List (Option IVal)) : Term → Option IdCVal
  | .var i => if i == d then some (.cSub 0 (RLin.const 0)) else if i < d then none else match env[i - d - 1]? with | some (some v) => some (.fixed v) | _ => none
  | .lam b => match evalIdC base (d + 1) env b with
    | some (.cSub add sub) => if sub == RLin.const 0 then some (.cSub (add + 1) sub) else none
    | _ => (base (List.replicate (d + 1) none ++ env) (.lam b)).map .fixed
  | .app f a => match evalIdC base d env f with
    | some (.fixed (.c r 0)) => if 1 ≤ r.c then match evalIdC base d env a with
        | some (.cSub add sub) => if 2 ≤ r.c || sub == RLin.const 0 then some (.cSub add (RLin.add sub r)) else none
        | some (.cLe sub) => if r == sub then some (.cSub 0 (RLin.add sub r)) else none | _ => none
      else none
    | some (.cSub add sub) =>
      if add == 0 && sub == RLin.const 0 then some (.cSub 0 (RLin.const 1))
      else match evalIdC base d env a with
        | some (.fixed (.idW 0)) => if add == 0 then some (.cSub 0 (RLin.add sub (RLin.const 1))) else none
        | some (.cSub add2 sub2) => match add with
          | add' + 1 => if add2 == 0 && sub2 == sub then some (.cSub add' sub)
            else if add' == 0 && add2 == 0 && sub2 == RLin.const 0 && 1 ≤ sub.c then some (.cLe sub) else none
          | 0 => none
        | _ => none
    | _ => none
theorem evalIdC_sound {base : List (Option IVal) → Term → Option IVal} {nvid : Nat} {ρ : Nat → Nat}
    (hbase : ∀ env' u v, base env' u = some v → (∀ (i : Nat) (iv : IVal), env'[i]? = some (some iv) → iv.lt nvid) →
      ∀ Γ', (∀ (i : Nat) (iv : IVal), env'[i]? = some (some iv) → Γ' i (iEnc (iv.mark ρ))) → IM Γ' u (iEnc (v.mark ρ)))
    (d : Nat) (env : List (Option IVal)) (henvLt : ∀ (i : Nat) (iv : IVal), env[i]? = some (some iv) → iv.lt nvid)
    (t : Term) (v : IdCVal) (h : evalIdC base d env t = some v) (s k : Nat) (hk : 1 ≤ k) (Γ : Env)
    (hd : Γ d (iEnc (.c (s + 2) k))) (he : ∀ (i : Nat) (iv : IVal), env[i]? = some (some iv) → Γ (d + 1 + i) (iEnc (iv.mark ρ))) :
    v.Holds ρ s k Γ t := by
  induction t generalizing d v Γ with
  | var i =>
    simp only [evalIdC] at h; split at h
    · rename_i eq; cases Option.some.inj h
      simpa [IdCVal.Holds, RLin.const, RLin.eval, cDrop, show (k == 0) = false by simp; omega] using MarkedB.ref ((beq_iff_eq ..).mp eq ▸ hd)
    · (split at h <;> try (cases h; done)); rename_i hne _
      have eq : d + 1 + (i - d - 1) = i := by have : i ≠ d := fun e => hne ((beq_iff_eq ..).mpr e); omega
      cases hl : env[i - d - 1]? with | none => simp [hl] at h | some o => cases o with | none => simp [hl] at h | some iv => simp [hl] at h; subst h; exact .ref (eq ▸ he _ _ hl)
  | lam b ih =>
    simp only [evalIdC] at h
    have hfb : (base (List.replicate (d + 1) none ++ env) (lam b)).map IdCVal.fixed = some v → v.Holds ρ s k Γ (lam b) := fun hm => by
      cases hb0 : base (List.replicate (d + 1) none ++ env) (lam b) with | none => simp [hb0] at hm | some iv =>
        simp [hb0] at hm; subst hm; exact hbase _ _ _ hb0 (padEnv_lt henvLt) Γ (padEnv_ok (P := fun j (x : IVal) => Γ j (iEnc (x.mark ρ))) he)
    cases hb : evalIdC base (d + 1) env b with | none => simp only [hb] at h; exact hfb h | some bv => cases bv with
      | cSub add sub =>
        simp only [hb] at h; (split at h <;> try (cases h; done)); rename_i hs0; cases Option.some.inj h
        obtain rfl : sub = RLin.const 0 := (beq_iff_eq ..).mp hs0
        have subH := ih (d + 1) (.cSub add (RLin.const 0)) hb (push Γ none) hd fun i iv hi => by rw [show d + 1 + 1 + i = (d + 1 + i) + 1 by omega]; exact he i iv hi
        simp only [IdCVal.Holds, RLin.const, RLin.eval, List.map_nil, List.sum_nil, Nat.add_zero, cDrop, show (k + add == 0) = false by simp; omega, Bool.false_eq_true, Nat.zero_le, ↓reduceIte, Nat.sub_zero] at subH
        have hcw := imCWrap subH; have hz0 : (RLin.const 0).eval ρ = 0 := rfl
        simp only [IdCVal.Holds, hz0, cDrop, show (k + (add + 1) == 0) = false by simp, Bool.false_eq_true, ↓reduceIte, Nat.zero_le, Nat.sub_zero]
        simpa [Nat.add_assoc] using hcw
      | _ => simp only [hb] at h; exact hfb h
  | app f a il ir =>
    simp only [evalIdC] at h; cases hf : evalIdC base d env f with | none => simp [hf] at h | some fv =>
      have mf := il d fv hf Γ hd he; simp only [hf] at h; cases fv with
      | cLe _ => cases h
      | fixed iv => cases iv with
        | c r j => cases j with
          | succ _ => cases h
          | zero =>
            simp only at h; (split at h <;> try (cases h; done)); rename_i hrc
            have hrpos : 1 ≤ r.eval ρ := by cases r with | mk c vs => simp [RLin.eval] at hrc ⊢; omega
            obtain ⟨r', hr'⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r.eval ρ ≠ 0)
            have mf' : IM Γ f (iEnc (.c (r' + 1) 0)) := by simpa [IdCVal.Holds, IVal.mark, hr'] using mf
            cases ha : evalIdC base d env a with | none => simp [ha] at h | some av =>
              have ma := ir d av ha Γ hd he; simp only [ha] at h; cases av with
              | fixed _ => cases h
              | cSub add sub =>
                dsimp only at h; (split at h <;> try (cases h; done)); rename_i hguard; cases Option.some.inj h
                simp only [Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at hguard
                simp only [IdCVal.Holds, RLin.eval_add, hr'] at ma ⊢; unfold cDrop at ma ⊢
                simp only [show (k + add == 0) = false by simp; omega, Bool.false_eq_true, ↓reduceIte] at ma ⊢
                by_cases h1 : sub.eval ρ ≤ k + add
                · simp only [h1, ↓reduceIte] at ma
                  have hc := MarkedB.ap mf' (.cCallC r' s (k + add - sub.eval ρ)) (fun _ h' => by cases h'; exact ma)
                  unfold cDrop at hc
                  by_cases h2 : sub.eval ρ + (r' + 1) ≤ k + add
                  · simp only [h2, ↓reduceIte]; simp only [show (k + add - sub.eval ρ == 0) = false by simp; omega, Bool.false_eq_true, show r' + 1 ≤ k + add - sub.eval ρ by omega, ↓reduceIte] at hc
                    simpa [show k + add - sub.eval ρ - (r' + 1) = k + add - (sub.eval ρ + (r' + 1)) by omega] using hc
                  · simp only [h2, ↓reduceIte]
                    by_cases hz : k + add - sub.eval ρ = 0
                    · simp only [hz, BEq.refl, ↓reduceIte] at hc; exact imSubBad hc (by intro h'; cases h')
                    · simp only [show (k + add - sub.eval ρ == 0) = false by simp [hz], Bool.false_eq_true, show ¬ (r' + 1 ≤ k + add - sub.eval ρ) by omega, ↓reduceIte] at hc; exact hc
                · simp only [h1, ↓reduceIte] at ma; simp only [show ¬ (sub.eval ρ + (r' + 1) ≤ k + add) by omega, ↓reduceIte]
                  have hr2 : r' ≠ 0 := by
                    rcases hguard with hrc2 | rfl
                    · cases r with | mk c vs => simp [RLin.eval] at hrc2 hr'; omega
                    · exact absurd (Nat.zero_le _) h1
                  have hci := MarkedB.ap mf' (.cCallId (r' + 1) 0 (by omega)) (fun _ h' => by cases h'; exact ma)
                  simp only [show (r' + 1 == 1) = false by simp [hr2], Bool.false_and, Bool.false_eq_true, ↓reduceIte, Nat.zero_sub] at hci; exact hci
              | cLe sub =>
                dsimp only at h; (split at h <;> try (cases h; done)); rename_i heqr; cases Option.some.inj h; obtain rfl : r = sub := (beq_iff_eq ..).mp heqr
                simp only [IdCVal.Holds, RLin.eval_add, hr', Nat.add_zero, cDrop, show (k == 0) = false by simp; omega, Bool.false_eq_true, ↓reduceIte]
                by_cases h1 : r' + 1 ≤ k
                · have hc := MarkedB.ap mf' (.cCallC r' s (k - (r' + 1))) (fun _ h' => by cases h'; simpa [hr'] using ma.1 (by omega))
                  unfold cDrop at hc
                  by_cases h2 : (r' + 1) + (r' + 1) ≤ k
                  · simp only [h2, ↓reduceIte]; simp only [show (k - (r' + 1) == 0) = false by simp; omega, Bool.false_eq_true, show r' + 1 ≤ k - (r' + 1) by omega, ↓reduceIte] at hc
                    simpa [show k - (r' + 1) - (r' + 1) = k - (r' + 1 + (r' + 1)) by omega] using hc
                  · simp only [h2, ↓reduceIte]
                    by_cases hz : k - (r' + 1) = 0
                    · simp only [hz, BEq.refl, ↓reduceIte] at hc; exact imSubBad hc (by intro h'; cases h')
                    · simp only [show (k - (r' + 1) == 0) = false by simp [hz], Bool.false_eq_true, show ¬ (r' + 1 ≤ k - (r' + 1)) by omega, ↓reduceIte] at hc; exact hc
                · simp only [show ¬ ((r' + 1) + (r' + 1) ≤ k) by omega, ↓reduceIte]
                  rcases ma.2 (by omega) with hid | ⟨m, hmLt, hmc⟩
                  · have hci := MarkedB.ap mf' (.cCallId (r' + 1) 0 (by omega)) (fun _ h' => by cases h'; exact hid)
                    have hr2 : r' ≠ 0 := by omega
                    simp only [show (r' + 1 == 1) = false by simp [hr2], Bool.false_and, Bool.false_eq_true, ↓reduceIte, Nat.zero_sub] at hci; exact hci
                  · have hc := MarkedB.ap mf' (.cCallC r' s m) (fun _ h' => by cases h'; exact hmc)
                    unfold cDrop at hc; by_cases hm0 : m = 0
                    · simp only [hm0, BEq.refl, ↓reduceIte] at hc; exact imSubBad hc (by intro h'; cases h')
                    · simp only [show (m == 0) = false by simp [hm0], Bool.false_eq_true, show ¬ (r' + 1 ≤ m) by omega, ↓reduceIte] at hc; exact hc
        | _ => cases h
      | cSub add sub =>
        dsimp only at h
        by_cases h00 : (add == 0 && sub == RLin.const 0) = true
        · simp only [h00, ↓reduceIte] at h; cases Option.some.inj h; simp only [Bool.and_eq_true, beq_iff_eq] at h00; obtain ⟨rfl, rfl⟩ := h00
          have hz0 : (RLin.const 0).eval ρ = 0 := rfl; have hz1 : (RLin.const 1).eval ρ = 1 := rfl
          simp only [IdCVal.Holds, hz0, hz1, Nat.add_zero, cDrop, show (k == 0) = false by simp; omega, Nat.zero_le, Nat.sub_zero, Bool.false_eq_true, ↓reduceIte, hk] at mf ⊢
          obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0); exact .ap mf (.cUnwrap (s + 2) k') (fun _ h' => by cases h')
        · rw [ite_eq_right_iff.mpr (fun hc => absurd hc h00)] at h
          cases ha : evalIdC base d env a with | none => simp [ha] at h | some av =>
            have ma := ir d av ha Γ hd he; simp only [ha] at h; cases av with
            | fixed iv => cases iv with
              | idW j => cases j with
                | succ _ => cases h
                | zero =>
                  simp only at h; (split at h <;> try (cases h; done)); rename_i ha0; cases Option.some.inj h; obtain rfl : add = 0 := (beq_iff_eq ..).mp ha0
                  have h1c : (RLin.const 1).eval ρ = 1 := rfl
                  simp only [IdCVal.Holds, Nat.add_zero, RLin.eval_add, h1c, cDrop, show (k == 0) = false by simp; omega, Bool.false_eq_true, ↓reduceIte] at mf ⊢
                  by_cases h1 : sub.eval ρ + 1 ≤ k
                  · simp only [show sub.eval ρ ≤ k by omega, ↓reduceIte] at mf; simp only [h1, ↓reduceIte]
                    rw [show k - sub.eval ρ = (k - (sub.eval ρ + 1)) + 1 by omega] at mf; exact .ap mf (.cUnwrap (s + 2) _) (fun _ h' => by cases h')
                  · simp only [h1, ↓reduceIte]; by_cases heq : sub.eval ρ = k
                    · simp only [heq, Nat.le_refl, ↓reduceIte, Nat.sub_self] at mf
                      have hci := MarkedB.ap mf (.cCallId (s + 2) 0 (by omega)) (fun _ h' => by cases h'; exact ma)
                      simp only [show (s + 2 == 1) = false by simp, Bool.false_and, Bool.false_eq_true, ↓reduceIte, Nat.zero_sub] at hci; exact hci
                    · simp only [show ¬ (sub.eval ρ ≤ k) by omega, ↓reduceIte] at mf; exact .ap mf (.idApp (.idW 0) (by intro h'; cases h')) (fun _ h' => by cases h'; exact ma)
              | _ => cases h
            | cSub add2 sub2 => cases add with | zero => cases h | succ add' =>
                dsimp only at h
                by_cases hc1 : (add2 == 0 && sub2 == sub) = true
                · simp only [hc1, ↓reduceIte] at h; cases Option.some.inj h; simp only [Bool.and_eq_true, beq_iff_eq] at hc1; obtain ⟨rfl, rfl⟩ := hc1
                  simp only [IdCVal.Holds, Nat.add_zero, cDrop, show (k + (add' + 1) == 0) = false by simp,
                    show (k + add' == 0) = false by simp; omega, show (k == 0) = false by simp; omega, Bool.false_eq_true, ↓reduceIte] at mf ma ⊢
                  by_cases h1 : sub2.eval ρ ≤ k + add'
                  · simp only [show sub2.eval ρ ≤ k + (add' + 1) by omega, ↓reduceIte] at mf; simp only [h1, ↓reduceIte]
                    rw [show k + (add' + 1) - sub2.eval ρ = (k + add' - sub2.eval ρ) + 1 by omega] at mf; exact .ap mf (.cUnwrap (s + 2) _) (fun _ h' => by cases h')
                  · simp only [h1, ↓reduceIte]; by_cases heq : sub2.eval ρ = k + (add' + 1)
                    · simp only [heq, Nat.le_refl, ↓reduceIte, Nat.sub_self] at mf; simp only [show ¬ (sub2.eval ρ ≤ k) by omega, ↓reduceIte] at ma
                      have hci := MarkedB.ap mf (.cCallId (s + 2) 0 (by omega)) (fun _ h' => by cases h'; exact ma)
                      simp only [show (s + 2 == 1) = false by simp, Bool.false_and, Bool.false_eq_true, ↓reduceIte, Nat.zero_sub] at hci; exact hci
                    · simp only [show ¬ (sub2.eval ρ ≤ k + (add' + 1)) by omega, ↓reduceIte] at mf; simp only [show ¬ (sub2.eval ρ ≤ k) by omega, ↓reduceIte] at ma
                      exact .ap mf (.idApp (.idW 0) (by intro h'; cases h')) (fun _ h' => by cases h'; exact ma)
                · rw [ite_eq_right_iff.mpr (fun hc => absurd hc hc1)] at h
                  (split at h <;> try (cases h; done)); rename_i hc2; cases Option.some.inj h
                  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc2; obtain ⟨⟨⟨rfl, rfl⟩, rfl⟩, _⟩ := hc2
                  have hz0 : (RLin.const 0).eval ρ = 0 := rfl
                  simp only [IdCVal.Holds, hz0, Nat.zero_add, Nat.add_zero, Nat.sub_zero, cDrop,
                    show (k + 1 == 0) = false by simp, show (k == 0) = false by simp; omega, Nat.zero_le, Bool.false_eq_true, ↓reduceIte] at mf ma
                  refine ⟨fun hle => ?_, fun hlt => ?_⟩
                  · simp only [show sub.eval ρ ≤ k + 1 by omega, ↓reduceIte] at mf
                    rw [show k + 1 - sub.eval ρ = (k - sub.eval ρ) + 1 by omega] at mf; exact .ap mf (.cUnwrap (s + 2) _) (fun _ h' => by cases h')
                  · by_cases heq : sub.eval ρ = k + 1
                    · simp only [heq, Nat.le_refl, ↓reduceIte, Nat.sub_self] at mf
                      have hc := MarkedB.ap mf (.cCallC (s + 1) s k) (fun _ h' => by cases h'; exact ma)
                      unfold cDrop at hc; simp only [show (k == 0) = false by simp; omega, Bool.false_eq_true, ↓reduceIte] at hc
                      by_cases hsk : s + 2 ≤ k; simp only [hsk, ↓reduceIte] at hc; exact Or.inr ⟨k - (s + 2), by omega, hc⟩
                      simp only [hsk, ↓reduceIte] at hc; exact Or.inl hc
                    · simp only [show ¬ (sub.eval ρ ≤ k + 1) by omega, ↓reduceIte] at mf
                      exact Or.inr ⟨k, hlt, .ap mf (.idApp (.c (s + 2) k) (by intro h'; cases h')) (fun _ h' => by cases h'; exact ma)⟩
            | cLe _ => cases h

def checkSmallIds (f : Nat → Bool) : Nat → Bool | 0 => true | n + 1 => f n && checkSmallIds f n
theorem checkSmallIds_sound {f : Nat → Bool} {n : Nat} (h : checkSmallIds f n = true) : ∀ k, k < n → f k = true := by
  induction n with | zero => intro _ hlt; omega | succ n ih =>
    simp only [checkSmallIds, Bool.and_eq_true] at h; intro k hlt; by_cases heq : k = n; subst heq; exact h.1; exact ih h.2 k (by omega)
def evalIdR : Nat → Nat → List (Option IVal) → Term → Option IVal
  | 0, _, _, _ => none
  | fuel + 1, nvid, env, t => match t with
    | .var i => match env[i]? with | some (some v) => some v | _ => none
    | .app f a => match evalIdR fuel nvid env f with
      | some .bad => some .bad | some (.idW 0) => evalIdR fuel nvid env a | some (.idW (k + 1)) => some (.idW k)
      | some (.c r (k + 1)) => some (.c r k) | some .c0 => match evalIdR fuel nvid env a with | some (.idW 0) => some (.idW 0) | _ => none
      | some (.c r 0) => if 1 ≤ r.c then match evalIdR fuel nvid env a with
          | some .bad => some .bad
          | some (.idW k) => if r == RLin.const 1 && k == 0 then some .c0 else if 2 ≤ r.c && k < r.c then some (.idW 0) else if r.vs == [] then some (.idW (k - r.c)) else none
          | some (.c ra 0) => if 2 ≤ ra.c then some .bad else none
          | some (.c ra (ka + 1)) => if 2 ≤ ra.c && r.vs == [] && r.c ≤ ka + 1 then some (.c ra (ka + 1 - r.c)) else if 2 ≤ ra.c && ka + 1 < r.c then some (.idW 0) else none
          | _ => none
        else none
      | _ => none
    | .lam body => match evalIdR fuel nvid (none :: env) body with
      | some .bad => some .bad | some (.idW k) => some (.idW (k + 1)) | some (.c r k) => some (.c r (k + 1))
      | _ => if evalIdM 0 env body == some (.symM 0) then some (.idW 0) else
          let rs := env.filterMap fun o => match o with | some (.c r 0) => some r | _ => none
          let cands : List RLin := ([RLin.const 1, RLin.const 2, RLin.const 3] ++
            rs.flatMap fun r => [r, RLin.add r (RLin.const 1), RLin.scale2 r, RLin.add (RLin.scale2 r) (RLin.const 1)]).eraseDups
          match firstSome (fun R =>
            if 1 ≤ R.c && R.vs.all (· < nvid) && evalIdR fuel nvid (some .bad :: env) body == some .bad &&
               evalIdR fuel (nvid + 1) (some (.c ⟨2, [nvid]⟩ 0) :: env) body == some .bad &&
               evalIdC (evalIdR fuel nvid) 0 env body == some (.cSub 0 R) &&
               ((R.vs == [] && checkSmallIds (fun j => evalIdR fuel nvid (some (.idW j) :: env) body == some (if R.c == 1 && j == 0 then .c0 else .idW 0)) R.c &&
                  idSubEq (evalIdK (evalIdR fuel nvid) R.c 0 env body) R) ||
                (!(R.vs == []) && 2 ≤ R.c && idSubEq (evalIdK (evalIdR fuel nvid) 0 0 env body) R))
            then some (.c R 0) else none) cands with
          | some res => some res | none => if evalIdR fuel nvid (some (.idW 0) :: env) body == some (.idW 0) then some .c0 else none
theorem evalIdR_sound : ∀ fuel nvid env t v, evalIdR fuel nvid env t = some v →
    (∀ (i : Nat) (iv : IVal), env[i]? = some (some iv) → iv.lt nvid) →
    ∀ ρ Γ, (∀ (i : Nat) (iv : IVal), env[i]? = some (some iv) → Γ i (iEnc (iv.mark ρ))) → IM Γ t (iEnc (v.mark ρ)) := by
  intro fuel; induction fuel with | zero => intro _ _ _ _ h; cases h | succ fuel ih =>
  intro nvid env t v h henvLt ρ Γ henv; cases t with
  | var i => simp only [evalIdR] at h; cases hi : env[i]? with | none => simp [hi] at h | some o => cases o with | none => simp [hi] at h | some iv => simp [hi] at h; subst h; exact .ref (henv i iv hi)
  | app f a =>
    simp only [evalIdR] at h; cases hf : evalIdR fuel nvid env f with | none => simp [hf] at h | some fv =>
      have mf := ih nvid env f fv hf henvLt ρ Γ henv; simp only [hf] at h; cases fv with
      | bad => cases Option.some.inj h; exact .ap mf .absorb (fun _ h' => by cases h')
      | c0 => cases ha : evalIdR fuel nvid env a with | none => simp [ha] at h | some av => cases av with
        | idW k => (cases k with | succ _ => simp [ha] at h | zero => simp [ha] at h; subst h; exact .ap mf (.cCallId 0 0 fun _ => rfl) (fun _ h' => by cases h'; exact ih nvid env a _ ha henvLt ρ Γ henv)) | _ => simp [ha] at h
      | idW k => cases k with
        | zero => exact .ap mf (.idApp (v.mark ρ) (v.mark_ne_z ρ)) (fun _ h' => by cases h'; exact ih nvid env a v h henvLt ρ Γ henv)
        | succ k' => cases Option.some.inj h; exact .ap mf (.idUnwrap k') (fun _ h' => by cases h')
      | c r k => cases k with
        | succ k' => cases Option.some.inj h; exact .ap mf (.cUnwrap (r.eval ρ) k') (fun _ h' => by cases h')
        | zero =>
          dsimp only at h; (split at h <;> try (cases h; done)); rename_i hrc
          have hrpos : 1 ≤ r.eval ρ := by cases r with | mk c vs => simp [RLin.eval] at hrc ⊢; omega
          obtain ⟨r', hr'⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r.eval ρ ≠ 0)
          have mf' : IM Γ f (iEnc (.c (r' + 1) 0)) := by simpa [IVal.mark, hr'] using mf
          cases ha : evalIdR fuel nvid env a with | none => simp [ha] at h | some av =>
            have ma := ih nvid env a av ha henvLt ρ Γ henv; simp only [ha] at h; cases av with
            | bad => cases Option.some.inj h; exact .ap mf' (.cCallBad r') (fun _ h' => by cases h'; exact ma)
            | c0 => cases h
            | idW k =>
              dsimp only at h
              by_cases hc1 : (r == RLin.const 1 && k == 0) = true
              · simp only [hc1, ↓reduceIte] at h; cases Option.some.inj h; simp only [Bool.and_eq_true, beq_iff_eq] at hc1; obtain ⟨rfl, rfl⟩ := hc1
                have hr1 : r' = 0 := by simp [RLin.const, RLin.eval] at hr'; omega
                subst hr1; simpa [IVal.mark] using MarkedB.ap mf' (.cCallId 1 0 (by omega)) (fun _ h' => by cases h'; exact ma)
              · rw [ite_eq_right_iff.mpr (fun hc => absurd hc hc1)] at h
                by_cases hc2 : (decide (2 ≤ r.c) && decide (k < r.c)) = true
                · simp only [hc2, ↓reduceIte] at h; cases Option.some.inj h; simp only [Bool.and_eq_true, decide_eq_true_eq] at hc2
                  have hr2 : 2 ≤ r' + 1 := by cases r with | mk c vs => simp [RLin.eval] at hc2 hr'; omega
                  have hlt : k < r' + 1 := by cases r with | mk c vs => simp [RLin.eval] at hc2 hr'; omega
                  have hci := MarkedB.ap mf' (.cCallId (r' + 1) k (by omega)) (fun _ h' => by cases h'; exact ma)
                  simp only [show (r' + 1 == 1) = false by simp; omega, Bool.false_and, Bool.false_eq_true, ↓reduceIte, show k - (r' + 1) = 0 by omega] at hci; exact hci
                · rw [ite_eq_right_iff.mpr (fun hc => absurd hc hc2)] at h
                  (split at h <;> try (cases h; done)); rename_i hemp; cases Option.some.inj h
                  have hre : r' + 1 = r.c := by cases r with | mk c vs => simp at hemp; subst hemp; simp [RLin.eval] at hr' ⊢; omega
                  have hne10 : (r' + 1 == 1 && k == 0) = false := by
                    by_cases h1 : r.c = 1 ∧ k = 0
                    · exfalso; apply hc1; simp only [Bool.and_eq_true, beq_iff_eq]; cases r with | mk c vs => simp at hemp h1; subst hemp; exact ⟨by simp [RLin.const, h1.1], h1.2⟩
                    · simp; omega
                  have hci := MarkedB.ap mf' (.cCallId (r' + 1) k (by omega)) (fun _ h' => by cases h'; exact ma)
                  rw [hne10] at hci; simpa [IVal.mark, hre] using hci
            | c ra ka => cases ka with
              | zero =>
                dsimp only at h; (split at h <;> try (cases h; done)); rename_i hrac; cases Option.some.inj h
                have hra2 : 2 ≤ ra.eval ρ := by cases ra with | mk c vs => simp [RLin.eval] at hrac ⊢; omega
                obtain ⟨s, hs⟩ := Nat.exists_eq_add_of_le' hra2
                simpa [cDrop, IVal.mark] using MarkedB.ap mf' (.cCallC r' s 0) (fun _ h' => by cases h'; simpa [IVal.mark, hs] using ma)
              | succ ka' =>
                dsimp only at h
                by_cases hc1 : (decide (2 ≤ ra.c) && (r.vs == []) && decide (r.c ≤ ka' + 1)) = true
                · simp only [hc1, ↓reduceIte] at h; cases Option.some.inj h; simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc1
                  obtain ⟨⟨hra2', hemp⟩, hle⟩ := hc1
                  have hra2 : 2 ≤ ra.eval ρ := by cases ra with | mk c vs => simp [RLin.eval] at hra2' ⊢; omega
                  have hre : r' + 1 = r.c := by cases r with | mk c vs => simp at hemp; subst hemp; simp [RLin.eval] at hr' ⊢; omega
                  obtain ⟨s, hs⟩ := Nat.exists_eq_add_of_le' hra2
                  have hcc := MarkedB.ap mf' (.cCallC r' s (ka' + 1)) (fun _ h' => by cases h'; simpa [IVal.mark, hs] using ma)
                  simpa [cDrop, IVal.mark, hs, hre, hle] using hcc
                · rw [ite_eq_right_iff.mpr (fun hc => absurd hc hc1)] at h
                  (split at h <;> try (cases h; done)); rename_i hc2; cases Option.some.inj h; simp only [Bool.and_eq_true, decide_eq_true_eq] at hc2
                  have hra2 : 2 ≤ ra.eval ρ := by cases ra with | mk c vs => simp [RLin.eval] at hc2 ⊢; omega
                  have hlt : ka' + 1 < r' + 1 := by cases r with | mk c vs => simp [RLin.eval] at hc2 hr'; omega
                  obtain ⟨s, hs⟩ := Nat.exists_eq_add_of_le' hra2
                  have hcc := MarkedB.ap mf' (.cCallC r' s (ka' + 1)) (fun _ h' => by cases h'; simpa [IVal.mark, hs] using ma)
                  simpa [cDrop, IVal.mark, show ¬ (r' + 1 ≤ ka' + 1) by omega] using hcc
  | lam body =>
    simp only [evalIdR] at h
    have hfb : (if evalIdM 0 env body == some (.symM 0) then some (.idW 0) else
      match firstSome (fun R =>
        if 1 ≤ R.c && R.vs.all (· < nvid) && evalIdR fuel nvid (some .bad :: env) body == some .bad &&
           evalIdR fuel (nvid + 1) (some (.c ⟨2, [nvid]⟩ 0) :: env) body == some .bad &&
           evalIdC (evalIdR fuel nvid) 0 env body == some (.cSub 0 R) &&
           ((R.vs == [] && checkSmallIds (fun j => evalIdR fuel nvid (some (.idW j) :: env) body == some (if R.c == 1 && j == 0 then .c0 else .idW 0)) R.c &&
              idSubEq (evalIdK (evalIdR fuel nvid) R.c 0 env body) R) ||
            (!(R.vs == []) && 2 ≤ R.c && idSubEq (evalIdK (evalIdR fuel nvid) 0 0 env body) R))
        then some (.c R 0) else none) (([RLin.const 1, RLin.const 2, RLin.const 3] ++
          (env.filterMap fun o => match o with | some (.c r 0) => some r | _ => none).flatMap
            fun r => [r, RLin.add r (RLin.const 1), RLin.scale2 r, RLin.add (RLin.scale2 r) (RLin.const 1)]).eraseDups) with
      | some res => some res | none => if evalIdR fuel nvid (some (.idW 0) :: env) body == some (.idW 0) then some .c0 else none) = some v →
      IM Γ (lam body) (iEnc (v.mark ρ)) := by
      intro hfb; split at hfb
      · rename_i hm; cases Option.some.inj hfb
        exact imId0Lam fun m hmne => evalIdM_sound 0 env body (.symM 0) ((beq_iff_eq ..).mp hm) ρ m hmne _ rfl (fun i iv hi => by simpa [push, Nat.zero_add, Nat.add_comm 1 i] using henv i iv hi)
      · split at hfb
        · rename_i res hfs; cases Option.some.inj hfb
          obtain ⟨R, _, hR⟩ := firstSome_mem hfs; split at hR
          · rename_i hok; cases Option.some.inj hR
            simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq, List.all_eq_true, beq_iff_eq] at hok
            obtain ⟨⟨⟨⟨⟨hRc, _⟩, hbad⟩, hc0⟩, hcK⟩, hidK⟩ := hok
            have hRpos : 1 ≤ R.eval ρ := by cases R with | mk c vs => simp [RLin.eval] at hRc ⊢; omega
            obtain ⟨r', hr'⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : R.eval ρ ≠ 0)
            simp only [IVal.mark, hr']
            have hbase : ∀ env' u v', evalIdR fuel nvid env' u = some v' → (∀ (i : Nat) (iv : IVal), env'[i]? = some (some iv) → iv.lt nvid) →
                ∀ Γ', (∀ (i : Nat) (iv : IVal), env'[i]? = some (some iv) → Γ' i (iEnc (iv.mark ρ))) → IM Γ' u (iEnc (v'.mark ρ)) :=
              fun env' u v' hu hlt' Γ' hΓ' => ih nvid env' u v' hu hlt' ρ Γ' hΓ'
            apply imCFuncLam
            · exact ih nvid _ body .bad hbad (fun i iv hi => by cases i with | zero => cases hi; trivial | succ i => exact henvLt i iv hi) ρ _ (fun i iv hi => by cases i with | zero => cases hi; rfl | succ i => exact henv i iv hi)
            · intro k; rcases hidK with ⟨⟨hemp, hsm⟩, hidEq⟩ | ⟨⟨_, h2c⟩, hidEq⟩
              · have hRe : r' + 1 = R.c := by cases R with | mk c vs => simp at hemp; subst hemp; simp [RLin.eval] at hr' ⊢; omega
                by_cases hlt : k < R.c
                · have hs := (beq_iff_eq ..).mp (checkSmallIds_sound hsm k hlt)
                  have hres := ih nvid _ body _ hs (fun i iv hi => by cases i with | zero => cases hi; trivial | succ i => exact henvLt i iv hi) ρ (push Γ (some (iEnc (.idW k)))) (fun i iv hi => by cases i with | zero => cases hi; rfl | succ i => exact henv i iv hi)
                  rw [hRe]; by_cases hc10 : R.c = 1 ∧ k = 0
                  · simp [hc10.1, hc10.2] at hres ⊢; exact hres
                  · have hne : (R.c == 1 && k == 0) = false := by simp; omega
                    simp only [hc10, ↓reduceIte] at hres; rw [hne]; simpa [IVal.mark, show k - R.c = 0 by omega] using hres
                · have hres := idSubEq_holds hidEq (fun x hx => evalIdK_sound hbase R.c 0 env henvLt body x hx k (by omega) (push Γ (some (iEnc (.idW k)))) rfl (fun i iv hi => by simpa [push, Nat.zero_add, Nat.add_comm 1 i] using henv i iv hi))
                  have hne : (r' + 1 == 1 && k == 0) = false := by simp; omega
                  rw [hne]; simpa [hr'] using hres
              · have h2 : 2 ≤ r' + 1 := by cases R with | mk c vs => simp [RLin.eval] at h2c hr'; omega
                have hres := idSubEq_holds hidEq (fun x hx => evalIdK_sound hbase 0 0 env henvLt body x hx k (Nat.zero_le k) (push Γ (some (iEnc (.idW k)))) rfl (fun i iv hi => by simpa [push, Nat.zero_add, Nat.add_comm 1 i] using henv i iv hi))
                have hne : (r' + 1 == 1 && k == 0) = false := by simp; omega
                rw [hne]; simpa [hr'] using hres
            · intro s k; cases k with
              | zero =>
                let ρ' : Nat → Nat := fun j => if j = nvid then s else ρ j
                have hres := ih (nvid + 1) _ body .bad hc0
                  (fun i iv hi => by cases i with | zero => cases hi; intro y hy; simp at hy; omega | succ i => cases iv with | c r _ => intro y hy; exact Nat.lt_succ_of_lt (henvLt i _ hi y hy) | _ => trivial)
                  ρ' (push Γ (some (iEnc (.c (s + 2) 0)))) (fun i iv hi => by cases i with
                    | zero => cases hi; simp [push, IVal.mark, RLin.eval, ρ', Nat.add_comm]
                    | succ i =>
                      rw [push]; have heq : iv.mark ρ' = iv.mark ρ := by cases iv with | c r _ => simp only [IVal.mark]; rw [RLin.eval_agree ρ' ρ r fun y hy => by have := henvLt i _ hi y hy; simp [ρ', show y ≠ nvid by omega]] | _ => rfl
                      rw [heq]; exact henv i iv hi)
                simpa [cDrop, IVal.mark] using hres
              | succ k' =>
                have hres := evalIdC_sound hbase 0 env henvLt body (.cSub 0 R) hcK s (k' + 1) (Nat.succ_pos k') (push Γ (some (iEnc (.c (s + 2) (k' + 1))))) rfl (fun i iv hi => by simpa [push, Nat.zero_add, Nat.add_comm 1 i] using henv i iv hi)
                simpa [IdCVal.Holds, hr', Nat.add_zero] using hres
          · cases hR
        · split at hfb
          · rename_i hc0; cases Option.some.inj hfb
            exact imC0Lam (ih nvid _ body (.idW 0) ((beq_iff_eq ..).mp hc0) (fun i iv hi => by cases i with | zero => cases hi; trivial | succ i => exact henvLt i iv hi) ρ _ (fun i iv hi => by cases i with | zero => cases hi; rfl | succ i => exact henv i iv hi))
          · cases hfb
    cases h0 : evalIdR fuel nvid (none :: env) body with
    | none => simp only [h0] at h; exact hfb h
    | some bv => cases bv with
      | bad => simp [h0] at h; subst h; exact imQuiet (ih nvid _ body .bad h0 (fun i iv hi => by cases i with | zero => cases hi | succ i => exact henvLt i iv hi) ρ _ (fun i iv hi => by cases i with | zero => cases hi | succ i => exact henv i iv hi))
      | idW k => simp [h0] at h; subst h; exact imIdWrap (ih nvid _ body (.idW k) h0 (fun i iv hi => by cases i with | zero => cases hi | succ i => exact henvLt i iv hi) ρ _ (fun i iv hi => by cases i with | zero => cases hi | succ i => exact henv i iv hi))
      | c r k => simp [h0] at h; subst h; exact imCWrap (ih nvid _ body (.c r k) h0 (fun i iv hi => by cases i with | zero => cases hi | succ i => exact henvLt i iv hi) ρ _ (fun i iv hi => by cases i with | zero => cases hi | succ i => exact henv i iv hi))
      | c0 => simp only [h0] at h; exact hfb h
theorem idStripExtra {Γ t u n} (h : stripExtra n t = some u) (hu : IM Γ u (iEnc .bad)) : IM Γ t (iEnc .bad) := by
  induction n generalizing t with | zero => cases h; exact hu | succ _ ih => cases t with | app _ _ => exact .ap (ih h) .absorb (fun _ hm => by cases hm) | _ => cases h
def verifyL (t : Term) (pre : List Path) (lams extra : Nat) : Option (PLift (¬ HasNormalForm t)) := do
  let ⟨v, hw⟩ ← walk t pre
  match hl : stripLams lams v with
  | none => none
  | some u => match he : stripExtra extra u with
    | none => none
    | some w =>
      if hg : evalIdR 24 0 [] w = some .bad then
        return ⟨backwards hw (stripLams_bad hl (noNormalFormB safeB_Id preSafeB_Id rfl (idStripExtra he (evalIdR_sound 24 0 [] w .bad hg (fun _ _ h => by simp at h) (fun _ => 0) initial (fun _ _ h => by simp at h)))))⟩
      else none

-- ============================================================================
-- Part 2 (`Tag D`): `DelayRates` Guarded Rate Algebra (`rate ≤ 2 * s + k`)
-- ============================================================================
def dGuard (rate s k : Nat) : Bool := (s == 0) || decide (rate ≤ 2 * s + k)
def dDrop (rate s k : Nat) : Nat := if rate ≤ k then C s (k - rate) else 1
inductive DRule : Rule where
  | base : DRule 1 (some 0) 1 | absorb : DRule 1 none 1 | unwrap : DRule (C r (k + 1)) none (C r k)
  | call : dGuard (r + 1) s k = true → DRule (C (r + 1) 0) (some (C s k)) (dDrop (r + 1) s k)
theorem safeB_D : SafeB DRule (· = 1) where
  no_zero := by decide
  zero := by intro _ _ h; generalize he : (0 : Nat) = z at h; cases h with | @unwrap r k => have := C_pos r (k + 1); omega | @call r _ _ _ => have := C_pos (r + 1) 0; omega | _ => contradiction
  step_bad := fun _ hb => by subst hb; exact ⟨some 0, 1, .base, (fun _ hx => Option.some.inj hx.symm), rfl⟩
theorem preSafeB_D : PreSafeB DRule PreU (· = 1) where
  refl _ := Or.inl rfl
  zero_l _ h := by rcases h with rfl | ⟨_, h0⟩; rfl; exact absurd rfl h0
  zero_r _ h := by rcases h with rfl | ⟨h1, _⟩; rfl; omega
  bad_down _ _ h hb := by rcases h with rfl | ⟨rfl, _⟩; exact hb; rfl
  compat m1 m2 a b hp hr := by
    rcases hp with rfl | ⟨rfl, _⟩
    · exact ⟨a, b, hr, (fun x hx => ⟨x, hx, Or.inl rfl⟩), Or.inl rfl⟩
    · have hb0 : b ≠ 0 := by cases hr with | base | absorb => decide | unwrap => exact Nat.ne_of_gt (C_pos _ _) | call _ => unfold dDrop; split; exact Nat.ne_of_gt (C_pos _ _); decide
      exact ⟨none, 1, .absorb, (fun _ hx => by cases hx), Or.inr ⟨rfl, hb0⟩⟩
abbrev DM := MarkedB DRule PreU
theorem dmWeak {Γ1 Γ2 t m} (h : DM Γ1 t m) (hs : ∀ i x, Γ1 i x → Γ2 i x) : DM Γ2 t m := by
  induction h generalizing Γ2 with
  | ref hx => exact .ref (hs _ _ hx) | ap _ r _ ihf iha => exact .ap (ihf hs) r (fun j hj => iha j hj hs)
  | abs nz _ ih => exact .abs nz fun a b r => ih a b r fun i x hx => by cases i with | zero => exact hx | succ i => exact hs i x hx
  | sub _ hp ih => exact .sub (ih hs) hp
theorem dmQuiet {Γ t} (h : DM (push Γ none) t 1) : DM Γ (lam t) 1 := by
  apply MarkedB.abs (by decide); intro a b hr; generalize he : (1 : Nat) = z at hr
  cases hr with | base | absorb => exact dmWeak h (fun i x hx => by cases i with | zero => cases hx | succ i => exact hx) | unwrap | call _ => have := C_inj (r := 0) (k := 0) he; omega
theorem dmWrap {Γ t r k} (h : DM (push Γ none) t (C r k)) : DM Γ (lam t) (C r (k + 1)) := by
  apply MarkedB.abs (Nat.ne_of_gt (C_pos _ _)); intro a b hr; generalize he : C r (k + 1) = z at hr
  cases hr with | unwrap => obtain ⟨rfl, e⟩ := C_inj he; cases Nat.succ.inj e; exact h | base | absorb => have := C_inj (s := 0) (l := 0) he; omega | call _ => have := C_inj he; omega
theorem dmFunc {Γ t r} (h : ∀ s k, dGuard (r + 1) s k = true → DM (push Γ (some (C s k))) t (dDrop (r + 1) s k)) : DM Γ (lam t) (C (r + 1) 0) := by
  apply MarkedB.abs (Nat.ne_of_gt (C_pos _ _)); intro a b hr; generalize he : C (r + 1) 0 = z at hr
  cases hr with | call hg => obtain ⟨e1, _⟩ := C_inj he; cases Nat.succ.inj e1; exact h _ _ hg | base | absorb => have := C_inj (s := 0) (l := 0) he; omega | unwrap => have := C_inj he; omega
def listSub : List Nat → List Nat → Bool | [], _ => true | x :: xs, ys => if ys.contains x then listSub xs (ys.erase x) else false
theorem listSub_sum {xs ys : List Nat} (h : listSub xs ys = true) (ρ : Nat → Nat) : (xs.map ρ).sum ≤ (ys.map ρ).sum := by
  induction xs generalizing ys with | nil => exact Nat.zero_le _ | cons x xs ih =>
    simp only [listSub] at h; (split at h <;> try (cases h; done)); rename_i hmem
    have hx : x ∈ ys := by simpa [List.contains_eq_mem] using hmem
    have hsum : ∀ (l : List Nat), x ∈ l → (l.map ρ).sum = ρ x + ((l.erase x).map ρ).sum := fun l hl => by
      induction l with | nil => cases hl | cons y l' ihl =>
        simp only [List.erase_cons]; by_cases hxy : (y == x) = true
        · simp only [hxy, ↓reduceIte, List.map_cons, List.sum_cons]; rw [(beq_iff_eq ..).mp hxy]
        · simp only [hxy, Bool.false_eq_true, ↓reduceIte, List.map_cons, List.sum_cons]
          have hxl : x ∈ l' := by cases List.mem_cons.mp hl with | inl h1 => exact absurd ((beq_iff_eq ..).mpr h1.symm) hxy | inr ht => exact ht
          have := ihl hxl; omega
    have h1 := ih h; have h2 := hsum ys hx; simp only [List.map_cons, List.sum_cons]; omega
def leRLin (a b : RLin) : Bool := decide (a.c ≤ b.c) && listSub a.vs b.vs
theorem leRLin_sound {a b : RLin} (h : leRLin a b = true) (ρ : Nat → Nat) : a.eval ρ ≤ b.eval ρ := by
  unfold leRLin at h; simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  have := listSub_sum h.2 ρ; cases a; cases b; simp [RLin.eval] at h this ⊢; omega
inductive DArgVal where | quiet | fixed (r : RLin) (k : Nat) | sym (p : Nat) (m : RLin) deriving DecidableEq
def DArgVal.Holds (ρ : Nat → Nat) (s k : Nat) (Γ : Env) (t : Term) : DArgVal → Prop
  | .quiet => DM Γ t 1 | .fixed r j => DM Γ t (C (r.eval ρ) j) | .sym p m => DM Γ t (dDrop (m.eval ρ) s (k + p))
def evalDArg (kPos : Bool) (R : RLin) (d : Nat) (env : List (Option (RLin × Nat))) : Term → Option DArgVal
  | .var i => if i == d then some (.sym 0 (RLin.const 0)) else if i < d then none else match env[i - d - 1]? with
      | some (some (r, j)) => if r == RLin.const 0 && j == 0 then some .quiet else some (.fixed r j) | _ => none
  | .lam b => match evalDArg kPos R (d + 1) env b with
    | some .quiet => some .quiet | some (.fixed r j) => some (.fixed r (j + 1))
    | some (.sym p m) => if m == RLin.const 0 then some (.sym (p + 1) m) else if kPos && p == 0 && m == RLin.const 1 then some (.sym 0 (RLin.const 0)) else none
    | none => none
  | .app f a => match evalDArg kPos R d env f with
    | some .quiet => some .quiet | some (.fixed r (j + 1)) => some (.fixed r j)
    | some (.sym 0 m) => if kPos && m == RLin.const 0 then some (.sym 0 (RLin.const 1)) else none
    | some (.sym (p + 1) m) => if m == RLin.const 0 then some (.sym p (RLin.const 0)) else none
    | some (.fixed r 0) => if 1 ≤ r.c then match evalDArg kPos R d env a with
        | some .quiet => some .quiet
        | some (.sym p m) => if p == 0 && leRLin (RLin.add m r) R then some (.sym 0 (RLin.add m r))
            else if p == 1 && m == RLin.const 0 && leRLin (subConst r 1) R then some (.sym 0 (subConst r 1)) else none
        | _ => none
      else none
    | none => none
theorem evalDArg_sound (kPos : Bool) (R : RLin) (d : Nat) (env : List (Option (RLin × Nat))) (t : Term) (v : DArgVal)
    (h : evalDArg kPos R d env t = some v) (ρ : Nat → Nat) (s k : Nat) (hk : kPos = true → 1 ≤ k)
    (hg : dGuard (R.eval ρ) s k = true) (Γ : Env) (hd : Γ d (C s k))
    (he : ∀ (i : Nat) (r : RLin) j, env[i]? = some (some (r, j)) → Γ (d + 1 + i) (C (r.eval ρ) j)) : v.Holds ρ s k Γ t := by
  induction t generalizing d v Γ with
  | var i =>
    simp only [evalDArg] at h; split at h
    · rename_i eq; cases Option.some.inj h; simpa [DArgVal.Holds, RLin.const, RLin.eval, dDrop] using MarkedB.ref ((beq_iff_eq ..).mp eq ▸ hd)
    · (split at h <;> try (cases h; done)); rename_i hne _
      have eq : d + 1 + (i - d - 1) = i := by have : i ≠ d := fun e => hne ((beq_iff_eq ..).mpr e); omega
      cases hl : env[i - d - 1]? with | none => simp [hl] at h | some o => cases o with | none => simp [hl] at h | some p =>
        rcases p with ⟨r, j⟩; simp only [hl] at h; split at h
        · rename_i hz; cases Option.some.inj h; simp only [Bool.and_eq_true, beq_iff_eq] at hz; obtain ⟨rfl, rfl⟩ := hz
          simpa [DArgVal.Holds, RLin.const, RLin.eval, C] using MarkedB.ref (eq ▸ he _ _ _ hl)
        · cases Option.some.inj h; exact .ref (eq ▸ he _ _ _ hl)
  | lam b ih =>
    simp only [evalDArg] at h; cases hb : evalDArg kPos R (d + 1) env b with | none => simp [hb] at h | some bv =>
      have sub := ih (d + 1) bv hb (push Γ none) hd fun i r j hi => by rw [show d + 1 + 1 + i = (d + 1 + i) + 1 by omega]; exact he i r j hi
      cases bv with
      | quiet => simp [hb] at h; subst h; exact dmQuiet sub | fixed r j => simp [hb] at h; subst h; exact dmWrap sub
      | sym p m =>
        simp only [hb] at h; by_cases hm0 : (m == RLin.const 0) = true
        · simp only [hm0, ↓reduceIte] at h; cases Option.some.inj h; obtain rfl : m = RLin.const 0 := (beq_iff_eq ..).mp hm0
          have sub' : DM (push Γ none) b (C s (k + p)) := by simpa [DArgVal.Holds, RLin.const, RLin.eval, dDrop] using sub
          simpa [DArgVal.Holds, RLin.const, RLin.eval, dDrop, Nat.add_assoc] using dmWrap sub'
        · rw [ite_eq_right_iff.mpr (fun hc => absurd hc hm0)] at h
          (split at h <;> try (cases h; done)); rename_i hcond; cases Option.some.inj h
          simp only [Bool.and_eq_true, beq_iff_eq] at hcond; obtain ⟨⟨hkp, rfl⟩, rfl⟩ := hcond; have hk1 := hk hkp
          have sub' : DM (push Γ none) b (C s (k - 1)) := by simpa [DArgVal.Holds, RLin.const, RLin.eval, dDrop, hk1] using sub
          simpa [DArgVal.Holds, RLin.const, RLin.eval, dDrop, show k - 1 + 1 = k by omega] using dmWrap sub'
  | app f a il ir =>
    simp only [evalDArg] at h; cases hf : evalDArg kPos R d env f with | none => simp [hf] at h | some fv =>
      have mf := il d fv hf Γ hd he; simp only [hf] at h; cases fv with
      | quiet => cases Option.some.inj h; exact .ap mf .absorb (fun _ h' => by cases h')
      | sym p m => cases p with
        | zero =>
          dsimp only at h; (split at h <;> try (cases h; done)); rename_i hcond; cases Option.some.inj h
          simp only [Bool.and_eq_true, beq_iff_eq] at hcond; obtain ⟨hkp, rfl⟩ := hcond; have hk1 := hk hkp
          obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
          have mf' : DM Γ f (C s (k' + 1)) := by simpa [DArgVal.Holds, RLin.const, RLin.eval, dDrop] using mf
          simpa [DArgVal.Holds, RLin.const, RLin.eval, dDrop] using (MarkedB.ap mf' .unwrap (fun _ h' => by cases h'))
        | succ p' =>
          dsimp only at h; (split at h <;> try (cases h; done)); rename_i hm0; cases Option.some.inj h; obtain rfl : m = RLin.const 0 := (beq_iff_eq ..).mp hm0
          have mf' : DM Γ f (C s ((k + p') + 1)) := by simpa [DArgVal.Holds, RLin.const, RLin.eval, dDrop, Nat.add_assoc] using mf
          simpa [DArgVal.Holds, RLin.const, RLin.eval, dDrop] using (MarkedB.ap mf' .unwrap (fun _ h' => by cases h'))
      | fixed r j => cases j with
        | succ j' => cases Option.some.inj h; exact .ap mf .unwrap (fun _ h' => by cases h')
        | zero =>
          dsimp only at h; (split at h <;> try (cases h; done)); rename_i hrc
          have hrpos : 1 ≤ r.eval ρ := by cases r with | mk c vs => simp [RLin.eval] at hrc ⊢; omega
          obtain ⟨r', hr'⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r.eval ρ ≠ 0)
          have mf' : DM Γ f (C (r' + 1) 0) := by simpa [DArgVal.Holds, hr'] using mf
          cases ha : evalDArg kPos R d env a with | none => simp [ha] at h | some av =>
            have ma := ir d av ha Γ hd he; simp only [ha] at h; cases av with
            | quiet => cases Option.some.inj h; exact .ap mf' (@DRule.call r' 0 0 (by simp [dGuard])) (fun _ h' => by cases h'; simpa [DArgVal.Holds, C] using ma)
            | fixed _ _ => cases h
            | sym p m =>
              dsimp only at h
              by_cases hc1 : (p == 0 && leRLin (RLin.add m r) R) = true
              · simp only [hc1, ↓reduceIte] at h; cases Option.some.inj h; simp only [Bool.and_eq_true, beq_iff_eq] at hc1; obtain ⟨rfl, hle⟩ := hc1
                have hleE : m.eval ρ + (r' + 1) ≤ R.eval ρ := by have := leRLin_sound hle ρ; rwa [RLin.eval_add, hr'] at this
                simp only [DArgVal.Holds, Nat.add_zero, RLin.eval_add, hr'] at ma ⊢; unfold dDrop at ma ⊢
                by_cases hmk : m.eval ρ ≤ k
                · simp only [hmk, ↓reduceIte] at ma
                  have hgd : dGuard (r' + 1) s (k - m.eval ρ) = true := by simp only [dGuard, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hg ⊢; rcases hg with hs0 | hle2; exact Or.inl hs0; exact Or.inr (by omega)
                  have hc := MarkedB.ap mf' (.call hgd) (fun _ h' => by cases h'; exact ma); unfold dDrop at hc
                  by_cases h2 : m.eval ρ + (r' + 1) ≤ k
                  · simp only [h2, ↓reduceIte]; simp only [show r' + 1 ≤ k - m.eval ρ by omega, ↓reduceIte] at hc; simpa [show k - m.eval ρ - (r' + 1) = k - (m.eval ρ + (r' + 1)) by omega] using hc
                  · simp only [h2, ↓reduceIte]; simp only [show ¬ (r' + 1 ≤ k - m.eval ρ) by omega, ↓reduceIte] at hc; exact hc
                · simp only [hmk, ↓reduceIte] at ma; simp only [show ¬ (m.eval ρ + (r' + 1) ≤ k) by omega, ↓reduceIte]
                  exact .ap mf' (@DRule.call r' 0 0 (by simp [dGuard])) (fun _ h' => by cases h'; simpa [C] using ma)
              · rw [ite_eq_right_iff.mpr (fun hc => absurd hc hc1)] at h
                (split at h <;> try (cases h; done)); rename_i hc2; cases Option.some.inj h; simp only [Bool.and_eq_true, beq_iff_eq] at hc2; obtain ⟨⟨rfl, rfl⟩, hle⟩ := hc2
                have hsc : (subConst r 1).eval ρ = r' := by cases r with | mk c vs => simp [subConst, RLin.eval] at hrc hr' ⊢; omega
                have hleE : r' ≤ R.eval ρ := by have := leRLin_sound hle ρ; rwa [hsc] at this
                have hgd : dGuard (r' + 1) s (k + 1) = true := by simp only [dGuard, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hg ⊢; rcases hg with hs0 | hle2; exact Or.inl hs0; exact Or.inr (by omega)
                simp only [DArgVal.Holds, RLin.const, RLin.eval, dDrop] at ma
                have hc := MarkedB.ap mf' (.call hgd) (fun _ h' => by cases h'; exact ma); simp only [DArgVal.Holds, hsc, Nat.add_zero, dDrop] at hc ⊢
                by_cases h1 : r' ≤ k
                · simp only [h1, show r' + 1 ≤ k + 1 by omega, ↓reduceIte] at hc ⊢; simpa [show k + 1 - (r' + 1) = k - r' by omega] using hc
                · simp only [h1, show ¬ (r' + 1 ≤ k + 1) by omega, ↓reduceIte] at hc ⊢; exact hc
def evalDelayR : Nat → Nat → List (Option (RLin × Nat)) → Term → Option (RLin × Nat)
  | 0, _, _, _ => none
  | fuel + 1, nvid, env, t => match t with
    | .var i => match env[i]? with | some (some p) => some p | _ => none
    | .app f a => match evalDelayR fuel nvid env f with
      | none => none
      | some (rf, kf) => if rf == RLin.const 0 && kf == 0 then some (RLin.const 0, 0) else match kf with
        | kf' + 1 => some (rf, kf')
        | 0 => if 1 ≤ rf.c then match evalDelayR fuel nvid env a with
            | none => none
            | some (ra, ka) => if ra == RLin.const 0 && ka == 0 then some (RLin.const 0, 0)
              else if leRLin rf (RLin.add (RLin.scale2 ra) (RLin.const ka)) then if ka == 0 then some (RLin.const 0, 0) else none else none
          else none
    | .lam body => match evalDelayR fuel nvid (none :: env) body with
      | some (r, k) => if r == RLin.const 0 && k == 0 then some (RLin.const 0, 0) else some (r, k + 1)
      | none =>
        let rs := env.filterMap fun o => match o with | some (r, 0) => if 1 ≤ r.c then some r else none | _ => none
        let cands : List RLin := ([RLin.const 1] ++ rs.flatMap fun r => [RLin.add (RLin.scale2 r) (RLin.const 1), subConst r 1]).eraseDups
        firstSome (fun R =>
          if 1 ≤ R.c && R.vs.all (· < nvid) then
            if evalDArg false R 0 env body == some (.sym 0 R) then some (R, 0)
            else if evalDelayR fuel nvid (some (RLin.const 0, 0) :: env) body == some (RLin.const 0, 0) && evalDArg true R 0 env body == some (.sym 0 R) then
              let lbs : List RLin := ([RLin.const 1] ++ rs.map fun r => RLin.add r (RLin.const 1)).eraseDups
              if lbs.any (fun lb => 1 ≤ lb.c && lb.vs.all (· < nvid) && leRLin (RLin.scale2 lb) (RLin.add R (RLin.const 1)) &&
                  evalDelayR fuel (nvid + 1) (some (RLin.add lb ⟨0, [nvid]⟩, 0) :: env) body == some (RLin.const 0, 0))
              then some (R, 0) else none
            else none
          else none) cands
theorem evalDelayR_sound : ∀ fuel nvid env t p, evalDelayR fuel nvid env t = some p →
    (∀ (i : Nat) (r : RLin) j, env[i]? = some (some (r, j)) → ∀ x ∈ r.vs, x < nvid) →
    ∀ ρ Γ, (∀ (i : Nat) (r : RLin) j, env[i]? = some (some (r, j)) → Γ i (C (r.eval ρ) j)) → DM Γ t (C (p.1.eval ρ) p.2) := by
  intro fuel; induction fuel with | zero => intro _ _ _ _ h; cases h | succ fuel ih =>
  intro nvid env t p h henvLt ρ Γ henv; cases t with
  | var i => simp only [evalDelayR] at h; cases hi : env[i]? with | none => simp [hi] at h | some o => cases o with | none => simp [hi] at h | some q => simp [hi] at h; subst h; exact .ref (henv i q.1 q.2 hi)
  | app f a =>
    simp only [evalDelayR] at h; cases hf : evalDelayR fuel nvid env f with | none => simp [hf] at h | some pf =>
      have mf := ih nvid env f pf hf henvLt ρ Γ henv; simp only [hf] at h
      by_cases hfz : (pf.1 == RLin.const 0 && pf.2 == 0) = true
      · simp only [hfz, ↓reduceIte] at h; cases Option.some.inj h; simp only [Bool.and_eq_true, beq_iff_eq] at hfz; rw [hfz.1, hfz.2] at mf
        simpa [RLin.const, RLin.eval, C] using (.ap (by simpa [RLin.const, RLin.eval, C] using mf) .absorb (fun _ hm => by cases hm))
      · rw [ite_eq_right_iff.mpr (fun hc => absurd hc hfz)] at h; cases hkf : pf.2 with
        | succ kf' => simp only [hkf] at h; cases Option.some.inj h; rw [hkf] at mf; exact .ap mf .unwrap (fun _ hm => by cases hm)
        | zero =>
          simp only [hkf] at h; rw [hkf] at mf; (split at h <;> try (cases h; done)); rename_i hrc
          have hrpos : 1 ≤ pf.1.eval ρ := by cases hpf : pf.1 with | mk c vs => rw [hpf] at hrc; simp [RLin.eval] at hrc ⊢; omega
          obtain ⟨r', hr'⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : pf.1.eval ρ ≠ 0)
          have mf' : DM Γ f (C (r' + 1) 0) := by simpa [hr'] using mf
          cases ha : evalDelayR fuel nvid env a with | none => simp [ha] at h | some pa =>
            have ma := ih nvid env a pa ha henvLt ρ Γ henv; simp only [ha] at h
            by_cases haz : (pa.1 == RLin.const 0 && pa.2 == 0) = true
            · simp only [haz, ↓reduceIte] at h; cases Option.some.inj h; simp only [Bool.and_eq_true, beq_iff_eq] at haz; rw [haz.1, haz.2] at ma
              simpa [RLin.const, RLin.eval, C, dDrop] using MarkedB.ap mf' (@DRule.call r' 0 0 (by simp [dGuard])) (fun _ hm => by cases hm; simpa [RLin.const, RLin.eval] using ma)
            · rw [ite_eq_right_iff.mpr (fun hc => absurd hc haz)] at h
              (split at h <;> try (cases h; done)); rename_i hle; (split at h <;> try (cases h; done)); rename_i hka0; cases Option.some.inj h
              obtain hka : pa.2 = 0 := (beq_iff_eq ..).mp hka0; rw [hka] at ma
              have hleE : r' + 1 ≤ 2 * pa.1.eval ρ := by have := leRLin_sound hle ρ; rw [hr', RLin.eval_add, rlin_eval_scale2, hka] at this; have h0 : (RLin.const 0).eval ρ = 0 := rfl; rw [h0] at this; omega
              have hgd : dGuard (r' + 1) (pa.1.eval ρ) 0 = true := by simp only [dGuard, Bool.or_eq_true, decide_eq_true_eq]; exact Or.inr (by omega)
              simpa [RLin.const, RLin.eval, C, dDrop] using MarkedB.ap mf' (.call hgd) (fun _ hm => by cases hm; exact ma)
  | lam body =>
    simp only [evalDelayR] at h; cases h0 : evalDelayR fuel nvid (none :: env) body with
    | some q =>
      simp only [h0] at h
      have hsub := ih nvid (none :: env) body q h0 (fun i r j hi => by cases i with | zero => cases hi | succ i => exact henvLt i r j hi) ρ (push Γ none) (fun i r j hi => by cases i with | zero => cases hi | succ i => exact henv i r j hi)
      split at h
      · rename_i hz; cases Option.some.inj h; simp only [Bool.and_eq_true, beq_iff_eq] at hz; rw [hz.1, hz.2] at hsub
        simpa [RLin.const, RLin.eval, C] using dmQuiet (by simpa [RLin.const, RLin.eval, C] using hsub)
      · cases Option.some.inj h; exact dmWrap hsub
    | none =>
      simp only [h0] at h; obtain ⟨R, _, hR⟩ := firstSome_mem h; (split at hR <;> try (cases hR; done)); rename_i hRok
      simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hRok
      have hRpos : 1 ≤ R.eval ρ := by cases R with | mk c vs => simp [RLin.eval] at hRok ⊢; omega
      obtain ⟨r', hr'⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : R.eval ρ ≠ 0)
      by_cases hall : (evalDArg false R 0 env body == some (.sym 0 R)) = true
      · simp only [hall, ↓reduceIte] at hR; cases Option.some.inj hR; simp only [hr']
        apply dmFunc; intro s k hgd
        have hres := evalDArg_sound false R 0 env body (.sym 0 R) ((beq_iff_eq ..).mp hall) ρ s k (fun hc => by cases hc) (hr' ▸ hgd) (push Γ (some (C s k))) rfl (fun i r j hi => by simpa [push, Nat.zero_add, Nat.add_comm 1 i] using henv i r j hi)
        simpa [DArgVal.Holds, hr', Nat.add_zero] using hres
      · rw [ite_eq_right_iff.mpr (fun hc => absurd hc hall)] at hR
        (split at hR <;> try (cases hR; done)); rename_i hbd; (split at hR <;> try (cases hR; done)); rename_i hlbs; cases Option.some.inj hR
        simp only [Bool.and_eq_true, beq_iff_eq] at hbd; obtain ⟨lb, _, hlbOk⟩ := List.any_eq_true.mp hlbs
        simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, beq_iff_eq] at hlbOk
        obtain ⟨⟨⟨_, hlbv⟩, hlbLe⟩, hbody0⟩ := hlbOk; simp only [hr']
        apply dmFunc; intro s k hgd; cases k with
        | succ k' =>
          have hres := evalDArg_sound true R 0 env body (.sym 0 R) hbd.2 ρ s (k' + 1) (fun _ => Nat.succ_pos k') (hr' ▸ hgd) (push Γ (some (C s (k' + 1)))) rfl (fun i r j hi => by simpa [push, Nat.zero_add, Nat.add_comm 1 i] using henv i r j hi)
          simpa [DArgVal.Holds, hr', Nat.add_zero] using hres
        | zero => cases s with
          | zero =>
            have hres := ih nvid _ body (RLin.const 0, 0) hbd.1 (fun i r j hi => by cases i with | zero => cases hi; intro _ hx; cases hx | succ i => exact henvLt i r j hi) ρ (push Γ (some (C 0 0))) (fun i r j hi => by cases i with | zero => cases hi; simp [RLin.const, RLin.eval]; rfl | succ i => exact henv i r j hi)
            simpa [dDrop, RLin.const, RLin.eval, C] using hres
          | succ s' =>
            have hleS : lb.eval ρ ≤ s' + 1 := by
              have h1 := leRLin_sound hlbLe ρ; rw [rlin_eval_scale2, RLin.eval_add, hr'] at h1; have hc1 : (RLin.const 1).eval ρ = 1 := rfl; rw [hc1] at h1
              simp only [dGuard, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hgd; rcases hgd with h0' | h2 <;> omega
            let ρ' : Nat → Nat := fun j => if j = nvid then (s' + 1) - lb.eval ρ else ρ j
            have hres := ih (nvid + 1) _ body (RLin.const 0, 0) hbody0
              (fun i r j hi => by cases i with
                | zero => cases hi; intro y hy; simp only [RLin.add, List.mem_append, List.mem_singleton] at hy; rcases hy with h1 | rfl; exact Nat.lt_succ_of_lt (hlbv y h1); omega
                | succ i => intro y hy; exact Nat.lt_succ_of_lt (henvLt i r j hi y hy))
              ρ' (push Γ (some (C (s' + 1) 0))) (fun i r j hi => by cases i with
                | zero =>
                  cases hi; have hag : lb.eval ρ' = lb.eval ρ := RLin.eval_agree ρ' ρ lb fun y hy => by have := hlbv y hy; simp [ρ', show y ≠ nvid by omega]
                  change some (C (s' + 1) 0) = some (C ((lb.add ⟨0, [nvid]⟩).eval ρ') 0)
                  rw [RLin.eval_add, hag]; simp only [RLin.eval, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero, Nat.zero_add, ρ', ↓reduceIte]
                  have hsum : lb.c + (lb.vs.map ρ).sum = lb.eval ρ := rfl; rw [hsum, show lb.eval ρ + (s' + 1 - lb.eval ρ) = s' + 1 by omega]
                | succ i =>
                  rw [push, RLin.eval_agree ρ' ρ r fun y hy => by have := henvLt i r j hi y hy; simp [ρ', show y ≠ nvid by omega]]; exact henv i r j hi)
            simpa [dDrop, RLin.const, RLin.eval, C] using hres
theorem dmStripExtra {Γ t u n} (h : stripExtra n t = some u) (hu : DM Γ u 1) : DM Γ t 1 := by
  induction n generalizing t with | zero => cases h; exact hu | succ _ ih => cases t with | app _ _ => exact .ap (ih h) .absorb (fun _ hm => by cases hm) | _ => cases h
def verifyD (t : Term) (pre : List Path) (lams extra : Nat) : Option (PLift (¬ HasNormalForm t)) := do
  let ⟨v, hw⟩ ← walk t pre
  match hl : stripLams lams v with
  | none => none
  | some u => match he : stripExtra extra u with
    | none => none
    | some w =>
      if hg : evalDelayR 24 0 [] w = some (RLin.const 0, 0) then
        have hw1 : DM initial w 1 := by simpa [RLin.const, RLin.eval, C] using evalDelayR_sound 24 0 [] w (RLin.const 0, 0) hg (fun _ _ _ h => by simp at h) (fun _ => 0) initial (fun _ _ _ h => by simp at h)
        return ⟨backwards hw (stripLams_bad hl (noNormalFormB safeB_D preSafeB_D rfl (dmStripExtra he hw1)))⟩
      else none
-- Part 3: Unified `verifyRelayTerm`, `verifyBlcRelayLine`, Strict `audit`, `#guard`
def verifyRelayTerm (t : Term) (args : List String) : Option (PLift (¬ HasNormalForm t)) := match args with
  | ["L", pre, ls, es] => do verifyL t (← parseSteps pre) (← ls.toNat?) (← es.toNat?)
  | ["D", pre, ls, es] => do verifyD t (← parseSteps pre) (← ls.toNat?) (← es.toNat?) | _ => none
def checkLine (line : String) : Option {n : Nat // ∃ t, readLid n = some t ∧ ¬ HasNormalForm t} := do
  match line.trimAscii.toString.splitOn " " with
  | tag :: ns :: rest => let n ← ns.toNat?; match dec : readLid n with | none => none | some t => let ⟨h⟩ ← verifyRelayTerm t (tag :: rest); return ⟨n, t, dec, h⟩
  | _ => none
def verifyBlcRelayLine (dec : String → Option Term) (line : String) : Option Term := match line.trimAscii.toString.splitOn " " with
  | "BRy" :: tag :: bits :: rest => match dec bits with | none => none | some t => match verifyRelayTerm t (tag :: rest) with | some _ => some t | none => none
  | _ => none
theorem verifyBlcRelayLine_sound {dec : String → Option Term} {line : String} {t : Term} (h : verifyBlcRelayLine dec line = some t) : ¬ HasNormalForm t := by
  unfold verifyBlcRelayLine at h; cases hsp : line.trimAscii.toString.splitOn " " with
  | nil => rw [hsp] at h; cases h
  | cons kw tl =>
    rw [hsp] at h; by_cases hkw : kw = "BRy"
    · subst hkw; cases tl with | nil => cases h | cons tag tl2 => cases tl2 with | nil => cases h | cons bits rest =>
        cases hd : dec bits with
        | none => simp [hd] at h
        | some t' => cases hv : verifyRelayTerm t' (tag :: rest) with | none => simp [hd, hv] at h | some pf => simp [hd, hv] at h; subst h; exact pf.down
    · cases tl with | nil => simp at h | cons tag tl2 => cases tl2 with | nil => simp at h | cons bits rest => simp [hkw] at h
private def localCountOnes : List Char → Nat → Option (Nat × List Char)
  | '1' :: cs, acc => localCountOnes cs (acc + 1) | '0' :: cs, acc => some (acc, cs) | _, _ => none
private def localParseBlcAux : Nat → List Char → Nat → Option (Term × List Char)
  | 0, _, _ => none
  | fuel + 1, '0' :: '0' :: cs, depth => do let (b, r) ← localParseBlcAux fuel cs (depth + 1); return (.lam b, r)
  | fuel + 1, '0' :: '1' :: cs, depth => do let (f, m) ← localParseBlcAux fuel cs depth; let (a, r) ← localParseBlcAux fuel m depth; return (.app f a, r)
  | _ + 1, '1' :: cs, depth => do let (idx, r) ← localCountOnes cs 0; guard (idx < depth); return (.var idx, r) | _, _, _ => none
private def localParseBlc (bits : String) : Option Term := do let cs := bits.toList; let (t, r) ← localParseBlcAux (cs.length + 1) cs 0; guard r.isEmpty; return t
-- All 4 43b Relays + 44b delay_rates + 6 negative normalizer guards
#guard (verifyBlcRelayLine localParseBlc "BRy L 0100011010000101100001011100011001110100010 r 0 0").isSome
#guard (verifyBlcRelayLine localParseBlc "BRy L 0100011010000101100001110010111000110100010 r 0 0").isSome
#guard (verifyBlcRelayLine localParseBlc "BRy L 0100011010000110000101011100011001110100010 r,r 0 0").isSome
#guard (verifyBlcRelayLine localParseBlc "BRy L 0100011010000110000101110010111000110100010 r,r 0 0").isSome
#guard (verifyBlcRelayLine localParseBlc "BRy D 01000110100001100001110011100110000111000110 r 0 0").isSome
#guard (verifyBlcRelayLine localParseBlc "BRy L 0010 - 0 0").isNone && (verifyBlcRelayLine localParseBlc "BRy L 0100100010 r 0 0").isNone
#guard (verifyBlcRelayLine localParseBlc "BRy D 0010 - 0 0").isNone && (verifyBlcRelayLine localParseBlc "BRy D 0100100010 r 0 0").isNone
#guard (checkLine "L 0 - 0 0").isNone && (checkLine "D 21185 r 0 0").isNone
def audit (stream : IO.FS.Stream) (expected : Nat) : IO Unit := do
  if expected == 0 then throw (IO.userError "Relay audit requires expected > 0")
  let mut prev : Option Nat := none; let mut count := 0
  repeat
    let line ← stream.getLine
    if line.isEmpty then break
    if line.trimAscii.isEmpty then continue
    count := count + 1
    let some ⟨lid, _⟩ := checkLine line | throw (IO.userError s!"Relay certificate rejected at line {count}")
    if let some p := prev then
      if lid == p then throw (IO.userError s!"Duplicate Relay LID {lid} at line {count}")
      if lid < p then throw (IO.userError s!"Unsorted Relay LID {lid} after {p} at line {count}")
    unless count ≤ expected do throw (IO.userError s!"Relay count exceeded {expected} at line {count}")
    prev := some lid
  unless count == expected do throw (IO.userError s!"Expected {expected} Relay certs, read {count}")
  IO.println s!"Verified {count} Relay divergences"
end Limb.Theory.Relay
