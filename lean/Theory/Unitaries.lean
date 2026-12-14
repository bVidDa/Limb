import Theory.Rates

/-!
Generalized nested-λ affine rates (`Familias501`, tag `N`) and unitary-rate infinite
marking table (`Unitarias501`, tag `U`), with decidable kernel-verified checkers and
streaming `audit : IO.FS.Stream -> Nat -> IO Unit`.

Zero `sorry`, zero warnings, standard Lean axioms only (`propext`, `Classical.choice`, `Quot.sound`).
-/
namespace Limb.Theory.Unitaries
open Limb.Trap Limb.Trap.Term Limb.Verify Limb.Recurrence Limb.Theory.Schemes
open Limb.Theory.Rates (C C_pos C_inj iter holds act box takes wrapper function use ap finish
  Cap Sym symBox symBox_sound symAct symAct_sound evalSym evalSym_takes
  stripLams stripLams_bad stripExtra stripExtra_holds stripIter stripIter_eq)

theorem enlarge {R : Rule} {Γ Δ : Env} {t : Term} {m : Nat} (h : Marked R Γ t m)
    (sub : ∀ i j, Γ i j → Δ i j) : Marked R Δ t m := by
  induction h generalizing Δ with
  | ref hi => exact .ref (sub _ _ hi)
  | ap _ r _ il ir => exact .ap (il sub) r (fun m e => ir m e sub)
  | abs nz _ ih =>
    exact .abs nz fun a b r => ih a b r fun i j => by cases i with | zero => exact id | succ i => exact sub i j

-- ============================================================================
-- Part 1: Unitary-rate infinite marking table (`Unitarias501`, tag `U`)
-- ============================================================================

inductive UR : Rule where
  | base : UR 1 (some 0) 1 | absorb : UR 1 none 1
  | unwrap : UR (C s (k + 1)) none (C s k) | call : UR 2 (some (C s (k + 1))) (C s k)
  | pair : UR 2 (some 2) 1 | zeroArg : UR 2 (some 1) 1

theorem uSafe : Safe UR where
  one := UR.base
  zero := by
    intro a b h; generalize he : (0 : Nat) = z at h
    cases h with | @unwrap s k => have := C_pos s (k + 1); omega | _ => contradiction

abbrev UM := Marked UR

theorem uWrap (h : UM (push Γ none) t (C s k)) : UM Γ (lam t) (C s (k + 1)) := by
  apply Marked.abs (Nat.ne_of_gt (C_pos _ _)); intro a b rel; generalize he : C s (k + 1) = z at rel
  cases rel with
  | base | absorb => have := C_inj (s := 0) (l := 0) he; omega
  | call | pair | zeroArg => have := C_inj (s := 1) (l := 0) he; omega
  | unwrap => obtain ⟨rfl, e⟩ := C_inj he; cases Nat.succ.inj e; exact h

theorem uQuiet (h : UM (push Γ none) t 1) : UM Γ (lam t) 1 := by
  apply Marked.abs (by decide); intro a b rel; generalize he : (1 : Nat) = z at rel
  cases rel with
  | base | absorb => exact enlarge h fun i j hi => by cases i with | zero => contradiction | succ i => exact hi
  | unwrap => have := C_inj (r := 0) (k := 0) he; omega
  | call | pair | zeroArg => contradiction

theorem uActive (both : UM (push Γ (some 2)) t 1) (silent : UM (push Γ (some 1)) t 1)
    (layers : ∀ s k, UM (push Γ (some (C s (k + 1)))) t (C s k)) : UM Γ (lam t) 2 := by
  apply Marked.abs (by decide); intro a b rel; generalize he : (2 : Nat) = z at rel
  cases rel with
  | base | absorb => contradiction | unwrap => have := C_inj (r := 1) (k := 0) he; omega
  | pair => exact both | zeroArg => exact silent | call => exact layers _ _

theorem uMeet (f : UM Γ x 2) (a : UM Γ y 2) : UM Γ (app x y) 1 := .ap f UR.pair (by intro j e; cases e; exact a)
theorem uStill (f : UM Γ x 2) (a : UM Γ y 1) : UM Γ (app x y) 1 := .ap f UR.zeroArg (by intro j e; cases e; exact a)
theorem uCall (f : UM Γ x 2) (a : UM Γ y (C s (k + 1))) : UM Γ (app x y) (C s k) := .ap f UR.call (by intro j e; cases e; exact a)
theorem uIgnore (f : UM Γ x 1) : UM Γ (app x y) 1 := .ap f UR.absorb (by intro j e; contradiction)
theorem uPeel (f : UM Γ x (C s (k + 1))) : UM Γ (app x y) (C s k) := .ap f UR.unwrap (by intro j e; contradiction)

inductive LVal where | sym (n : Nat) | fixed (s k : Nat) deriving DecidableEq
def LVal.mark (s k : Nat) : LVal → Nat | .sym n => C s (k + n) | .fixed r l => C r l

def evalULayer (d : Nat) (env : List (Option (Nat × Nat))) : Term → Option LVal
  | var i =>
    if i == d then some (.sym 1) else if i < d then none
    else match env[i - d - 1]? with | some (some (r, l)) => some (.fixed r l) | _ => none
  | lam b => match evalULayer (d + 1) env b with
    | some (.sym n) => some (.sym (n + 1)) | some (.fixed 0 0) => some (.fixed 0 0)
    | some (.fixed r l) => some (.fixed r (l + 1)) | none => none
  | app f a => match evalULayer d env f with
    | some (.sym (n + 1)) => some (.sym n) | some (.fixed r (l + 1)) => some (.fixed r l)
    | some (.fixed 0 0) => some (.fixed 0 0)
    | some (.fixed 1 0) => match evalULayer d env a with
      | some (.sym (n + 1)) => some (.sym n) | some (.fixed r (l + 1)) => some (.fixed r l)
      | some (.fixed 1 0) | some (.fixed 0 0) => some (.fixed 0 0) | _ => none
    | _ => none

theorem evalULayer_sound {t : Term} {env : List (Option (Nat × Nat))} {s k : Nat} {v : LVal}
    (h : evalULayer d env t = some v) (Γ : Env) (hd : Γ d (C s (k + 1)))
    (he : ∀ i r l, env[i]? = some (some (r, l)) → Γ (d + 1 + i) (C r l)) : UM Γ t (v.mark s k) := by
  induction t generalizing d Γ v with
  | var i =>
    simp only [evalULayer] at h; split at h
    · rename_i e; cases Option.some.inj h; exact .ref ((beq_iff_eq ..).mp e ▸ hd)
    · split at h
      · contradiction
      · rename_i hne hlt
        cases hl : env[i - d - 1]? with
        | none => simp [hl] at h
        | some o => cases o with
          | none => simp [hl] at h
          | some p =>
            simp [hl] at h; subst h
            have eq : d + 1 + (i - d - 1) = i := by have : i ≠ d := fun e => hne ((beq_iff_eq ..).mpr e); omega
            exact .ref (eq ▸ he _ _ _ hl)
  | lam b ih =>
    simp only [evalULayer] at h
    cases hb : evalULayer (d + 1) env b with
    | none => simp [hb] at h
    | some lv =>
      have sub := ih hb (push Γ none) hd (fun i r l hi => by
        rw [show d + 1 + 1 + i = (d + 1 + i) + 1 by omega]; exact he i r l hi)
      cases lv with
      | sym n => simp [hb] at h; subst h; exact uWrap sub
      | fixed r l => cases r with
        | zero => cases l with | zero => simp [hb] at h; subst h; exact uQuiet sub | succ _ => simp [hb] at h; subst h; exact uWrap sub
        | succ _ => simp [hb] at h; subst h; exact uWrap sub
  | app f a il ir =>
    simp only [evalULayer] at h
    cases hf : evalULayer d env f with
    | none => simp [hf] at h
    | some lf =>
      have mf := il hf Γ hd he
      cases lf with
      | sym n => cases n with | zero => simp [hf] at h | succ _ => simp [hf] at h; subst h; exact uPeel mf
      | fixed r l => cases l with
        | succ _ => simp [hf] at h; subst h; exact uPeel mf
        | zero => cases r with
          | zero => simp [hf] at h; subst h; exact uIgnore mf
          | succ r => cases r with
            | succ _ => simp [hf] at h
            | zero =>
              simp [hf] at h; cases ha : evalULayer d env a with
              | none => simp [ha] at h
              | some la =>
                have ma := ir ha Γ hd he
                cases la with
                | sym n => cases n with | zero => simp [ha] at h | succ _ => simp [ha] at h; subst h; exact uCall mf ma
                | fixed ra la => cases la with
                  | succ _ => simp [ha] at h; subst h; exact uCall mf ma
                  | zero => cases ra with
                    | zero => simp [ha] at h; subst h; exact uStill mf ma
                    | succ ra => cases ra with | zero => simp [ha] at h; subst h; exact uMeet mf ma | succ _ => simp [ha] at h

def evalU (env : List (Option (Nat × Nat))) : Term → Option (Nat × Nat)
  | var i => match env[i]? with | some (some p) => some p | _ => none
  | app f a => match evalU env f with
    | some (r, l + 1) => some (r, l) | some (0, 0) => some (0, 0)
    | some (1, 0) => match evalU env a with
      | some (r, l + 1) => some (r, l) | some (1, 0) | some (0, 0) => some (0, 0) | _ => none
    | _ => none
  | lam b => match evalU (none :: env) b with
    | some (0, 0) => some (0, 0) | some (r, l) => some (r, l + 1)
    | none =>
      if evalU (some (1, 0) :: env) b == some (0, 0) &&
         evalU (some (0, 0) :: env) b == some (0, 0) &&
         evalULayer 0 env b == some (.sym 0) then some (1, 0) else none

theorem evalU_sound {t : Term} {env : List (Option (Nat × Nat))} {p : Nat × Nat}
    (h : evalU env t = some p) (Γ : Env)
    (he : ∀ i r l, env[i]? = some (some (r, l)) → Γ i (C r l)) : UM Γ t (C p.1 p.2) := by
  induction t generalizing env Γ p with
  | var i =>
    simp only [evalU] at h; cases hl : env[i]? with
    | none => simp [hl] at h | some o => cases o with | none => simp [hl] at h | some _ => simp [hl] at h; subst h; exact .ref (he _ _ _ hl)
  | app f a il ir =>
    simp only [evalU] at h; cases hf : evalU env f with
    | none => simp [hf] at h
    | some pf =>
      have mf := il hf Γ he; obtain ⟨rf, lf⟩ := pf
      cases lf with
      | succ _ => simp [hf] at h; subst h; exact uPeel mf
      | zero => cases rf with
        | zero => simp [hf] at h; subst h; exact uIgnore mf
        | succ rf => cases rf with
          | succ _ => simp [hf] at h
          | zero =>
            simp [hf] at h; cases ha : evalU env a with
            | none => simp [ha] at h
            | some pa =>
              have ma := ir ha Γ he; obtain ⟨ra, la⟩ := pa
              cases la with
              | succ _ => simp [ha] at h; subst h; exact uCall mf ma
              | zero => cases ra with
                | zero => simp [ha] at h; subst h; exact uStill mf ma
                | succ ra => cases ra with | zero => simp [ha] at h; subst h; exact uMeet mf ma | succ _ => simp [ha] at h
  | lam b ih =>
    simp only [evalU] at h; cases hb : evalU (none :: env) b with
    | some q =>
      have mb := ih hb (push Γ none) (fun i r l hi => by cases i with | zero => simp at hi | succ i => exact he i r l hi)
      obtain ⟨r, l⟩ := q; cases r with
      | zero => cases l with | zero => simp [hb] at h; subst h; exact uQuiet mb | succ _ => simp [hb] at h; subst h; exact uWrap mb
      | succ _ => simp [hb] at h; subst h; exact uWrap mb
    | none =>
      simp [hb] at h; obtain ⟨⟨⟨h1, h0⟩, hL⟩, hp⟩ := h; subst hp
      apply uActive
      · exact ih h1 (push Γ (some 2)) (fun i r l hi => by cases i with | zero => simp at hi; obtain ⟨rfl, rfl⟩ := hi; rfl | succ i => exact he i r l hi)
      · exact ih h0 (push Γ (some 1)) (fun i r l hi => by cases i with | zero => simp at hi; obtain ⟨rfl, rfl⟩ := hi; rfl | succ i => exact he i r l hi)
      · intro s k
        exact evalULayer_sound hL (push Γ (some (C s (k + 1)))) rfl (fun i r l hi => by
          rw [show 0 + 1 + i = i + 1 by omega]; exact he i r l hi)

theorem uStripExtra {n : Nat} {t u : Term} (h : stripExtra n t = some u) (hu : UM Γ u 1) : UM Γ t 1 := by
  induction n generalizing t with | zero => cases Option.some.inj h; exact hu | succ _ ih => cases t with | app _ _ => exact uIgnore (ih h) | _ => contradiction

-- ============================================================================
-- Part 2: Generalized nested-λ affine rates (`Familias501`, tag `N`)
-- ============================================================================

theorem rQuiet (h : holds (push Γ none) t (0, 0)) : holds Γ (lam t) (0, 0) := by
  apply Marked.abs (by decide); intro a b rel; change Limb.Theory.Rates.R 1 a b at rel
  generalize he : (1 : Nat) = z at rel
  cases rel with
  | base | absorb => exact enlarge h fun i j hi => by cases i with | zero => contradiction | succ i => exact hi
  | call => have := C_inj (r := 0) (k := 0) he; omega
  | unwrap => have := C_inj (r := 0) (k := 0) he; omega

theorem rIgnore (h : holds Γ t p) (skip : p.2 > 0 ∨ p.1 = 0) : holds Γ (app t u) (act p (0, 0)) := by
  obtain ⟨r, k⟩ := p; cases k with
  | succ _ => exact .ap h .unwrap (by intro j e; contradiction)
  | zero =>
    have hr : r = 0 := by simp at skip; exact skip
    subst hr; exact .ap h .absorb (by intro j e; contradiction)

def evalAbove1 (d : Nat) : Term → Option Sym
  | var i => if i == d then some (.y 0 0 0 0 0 (.zcap 0)) else if i == d + 1 then some (.x 0) else none
  | lam b => (evalAbove1 (d + 1) b).map symBox
  | app f a => match evalAbove1 d f with
    | none => none
    | some sf => match evalAbove1 d a with
      | some sa => symAct sf sa
      | none => match sf with
        | .cap (.zcap 0) => some (.cap (.zcap 0)) | .x (c + 1) => some (.x c)
        | .y 0 0 add 0 0 (.zcap 0) => some (if add > 0 then .y 0 0 (add - 1) 0 0 (.zcap 0) else .y 0 1 0 0 1 (.zcap 0))
        | _ => none

theorem evalAbove1_sound {d r s k : Nat} {t : Term} {sv : Sym} (hk : 1 ≤ k)
    (h : evalAbove1 d t = some sv) (Γ : Env) (hx : Γ (d + 1) (C (r + 1) 0)) (hy : Γ d (C s k)) :
    ∃ v, holds Γ t v ∧ sv.Holds r s k v := by
  induction t generalizing d Γ sv with
  | var i =>
    simp only [evalAbove1] at h; split at h
    · rename_i e; cases Option.some.inj h; exact ⟨(s, k), .ref ((beq_iff_eq ..).mp e ▸ hy), ⟨fun _ => ⟨by omega, by simp⟩, fun h0 => by omega⟩⟩
    · split at h
      · rename_i e; cases Option.some.inj h; exact ⟨(r + 1, 0), .ref ((beq_iff_eq ..).mp e ▸ hx), rfl⟩
      · contradiction
  | lam b ih =>
    simp only [evalAbove1, Option.map_eq_some_iff] at h; obtain ⟨sb, hb, rfl⟩ := h
    obtain ⟨v, mv, hv⟩ := ih hb (push Γ none) hx hy; exact ⟨box v, wrapper mv, symBox_sound hv⟩
  | app f a il ir =>
    simp only [evalAbove1] at h; cases hf : evalAbove1 d f with
    | none => simp [hf] at h
    | some sf =>
      obtain ⟨vf, mf, hvf⟩ := il hf Γ hx hy; cases ha : evalAbove1 d a with
      | some sa => simp [hf, ha] at h; obtain ⟨va, ma, hva⟩ := ir ha Γ hx hy; exact ⟨act vf va, ap mf ma, symAct_sound hvf hva h⟩
      | none =>
        simp [hf, ha] at h; cases sf with
        | cap c => cases c with
          | zcap n => cases n with
            | zero => cases Option.some.inj h; have eq : vf = (0, 0) := Prod.ext hvf.1 (Nat.eq_zero_of_le_zero hvf.2); subst eq; exact ⟨(0, 0), rIgnore mf (.inr rfl), ⟨rfl, Nat.le_refl 0⟩⟩
            | succ _ => contradiction
          | cap _ _ => contradiction
        | x c => cases c with | zero => contradiction | succ c => cases Option.some.inj h; rw [Sym.Holds] at hvf; subst hvf; exact ⟨(r + 1, c), rIgnore mf (.inl (Nat.succ_pos c)), rfl⟩
        | y aa bb add ta tb below =>
          cases aa <;> cases bb <;> cases ta <;> cases tb <;> cases below <;> try (simp at h)
          rename_i n; cases n with
          | succ _ => simp at h
          | zero =>
            simp at h; subst h; obtain ⟨_, eq⟩ := hvf.1 (by simp); simp at eq; subst eq
            have hpos : k + add > 0 := by omega
            have hi := rIgnore mf (u := a) (.inl hpos)
            have hae : act (s, k + add) (0, 0) = (s, k + add - 1) := by simp [act, hpos]
            rw [hae] at hi; split
            · exact ⟨(s, k + add - 1), hi, ⟨fun _ => ⟨by omega, by simp; omega⟩, fun h0 => by omega⟩⟩
            · exact ⟨(s, k + add - 1), hi, ⟨fun _ => ⟨by omega, by simp; omega⟩, fun h0 => by omega⟩⟩

def evalZero (d : Nat) : Term → Option Bool
  | var i => if i == d then some true else if i == d + 1 then some false else none
  | lam b => match evalZero (d + 1) b with | some true => some true | _ => none
  | app f a => match evalZero d f with
    | some true => some true
    | some false => match evalZero d a with | some true => some true | _ => none
    | none => none

theorem evalZero_sound {d r : Nat} {t : Term} {b : Bool} (h : evalZero d t = some b) (Γ : Env)
    (hx : Γ (d + 1) (C (r + 1) 0)) (hy : Γ d (C 0 0)) : holds Γ t (if b then (0, 0) else (r + 1, 0)) := by
  induction t generalizing d Γ b with
  | var i =>
    simp only [evalZero] at h; split at h
    · rename_i e; cases Option.some.inj h; exact .ref ((beq_iff_eq ..).mp e ▸ hy)
    · split at h
      · rename_i e; cases Option.some.inj h; exact .ref ((beq_iff_eq ..).mp e ▸ hx)
      · contradiction
  | lam body ih =>
    simp only [evalZero] at h; cases hb : evalZero (d + 1) body with
    | some z => cases z with | true => simp [hb] at h; subst h; exact rQuiet (ih hb (push Γ none) hx hy) | false => simp [hb] at h
    | none => simp [hb] at h
  | app f a il ir =>
    simp only [evalZero] at h; cases hf : evalZero d f with
    | none => simp [hf] at h
    | some bf => cases bf with
      | true => simp [hf] at h; subst h; exact rIgnore (il hf Γ hx hy) (.inr rfl)
      | false => cases ha : evalZero d a with
        | some ba => cases ba with
          | true => simp [hf, ha] at h; subst h; simpa [takes, Nat.not_le_of_lt (Nat.succ_pos r)] using use (il hf Γ hx hy) (ir ha Γ hx hy)
          | false => simp [hf, ha] at h
        | none => simp [hf, ha] at h

def evalNested (d : Nat) : Term → Option Sym
  | var i => if i == d then some (.y 0 0 0 0 0 (.zcap 0)) else if i == d + 1 then some (.x 0) else none
  | app f a => match evalNested d f, evalNested d a with | some sf, some sa => symAct sf sa | _, _ => none
  | lam b => match evalNested (d + 1) b with
    | some sv => some (symBox sv)
    | none => match d with
      | 0 => match evalAbove1 1 b, evalZero 1 b, evalSym 0 b with
        | some (.y 0 1 0 0 1 (.zcap 0)), some true, some (.y a2 (b2 + 1) 0 ta2 tb2 (.zcap 0)) =>
          if ta2 == a2 && tb2 == b2 + 1 then some (.y 0 0 0 0 1 (.cap 0 0)) else none
        | _, _, _ => none
      | _ + 1 => none

theorem evalNested_sound {d r s k : Nat} {t : Term} {sv : Sym} (h : evalNested d t = some sv)
    (Γ : Env) (hx : Γ (d + 1) (C (r + 1) 0)) (hy : Γ d (C s k)) : ∃ v, holds Γ t v ∧ sv.Holds r s k v := by
  induction t generalizing d Γ sv with
  | var i =>
    simp only [evalNested] at h; split at h
    · rename_i e; cases Option.some.inj h; exact ⟨(s, k), .ref ((beq_iff_eq ..).mp e ▸ hy), ⟨fun _ => ⟨by omega, by simp⟩, fun hk => by omega⟩⟩
    · split at h
      · rename_i e; cases Option.some.inj h; exact ⟨(r + 1, 0), .ref ((beq_iff_eq ..).mp e ▸ hx), rfl⟩
      · contradiction
  | app f a il ir =>
    simp only [evalNested] at h; cases hf : evalNested d f with
    | none => simp [hf] at h
    | some _ => cases ha : evalNested d a with
      | none => simp [hf, ha] at h
      | some _ => simp [hf, ha] at h; obtain ⟨vf, mf, hvf⟩ := il hf Γ hx hy; obtain ⟨va, ma, hva⟩ := ir ha Γ hx hy; exact ⟨act vf va, ap mf ma, symAct_sound hvf hva h⟩
  | lam b ih =>
    simp only [evalNested] at h; cases hb : evalNested (d + 1) b with
    | some _ => simp [hb] at h; subst h; obtain ⟨v, mv, hv⟩ := ih hb (push Γ none) hx hy; exact ⟨box v, wrapper mv, symBox_sound hv⟩
    | none =>
      cases d with
      | succ _ => simp [hb] at h
      | zero =>
        simp only [hb] at h
        split at h
        · rename_i a2 b2 ta2 tb2 h1 h0 hs
          split at h
          · rename_i cond; cases Option.some.inj h
            simp only [Bool.and_eq_true, beq_iff_eq] at cond; obtain ⟨rfl, rfl⟩ := cond
            cases k with
            | succ k' =>
              obtain ⟨v, mv, hv⟩ := evalAbove1_sound (Nat.succ_pos k') h1 (push Γ none) hx hy
              obtain ⟨_, eq⟩ := hv.1 (by simp); simp at eq; subst eq
              exact ⟨(s, k' + 1), by simpa [box] using wrapper mv, ⟨fun _ => ⟨by omega, by simp⟩, fun hlt => by omega⟩⟩
            | zero => cases s with
              | zero => exact ⟨(0, 0), rQuiet (evalZero_sound h0 (push Γ none) hx hy), ⟨fun hge => by omega, fun _ => by simp [Cap.Holds]⟩⟩
              | succ s' =>
                have mf : holds Γ (lam b) (ta2 * s' + b2 + 1, 0) :=
                  function fun s2 k2 => enlarge (evalSym_takes (Γ := fun _ _ => False) hs s' s2 k2)
                    fun i j hi => by cases i with | zero => exact hi | succ i => cases i with | zero => cases Option.some.inj hi; exact hy | succ _ => exact False.elim hi
                exact ⟨(ta2 * s' + b2 + 1, 0), mf, ⟨fun hge => by omega, fun _ => by simp [Cap.Holds]⟩⟩
          · contradiction
        · contradiction

def verifiedN (n : Nat) (pre : List Path) (lams extra p a b : Nat) :
    Option (PLift (∃ t, readLid n = some t ∧ ¬ HasNormalForm t)) := do
  match dec : readLid n with
  | none => none
  | some t =>
    let ⟨v, hw⟩ ← walk t pre
    match hl : stripLams lams v with
    | none => none
    | some u => match he : stripExtra extra u with
      | some (app f g) =>
        if hfg : f = g then match hf : f with
          | lam body => match hi : stripIter (p + 1) body with
            | some (lam z) =>
              if hsym : evalNested 0 z = some (.y a (b + 1) 0 a (b + 1) (.zcap 0)) then
                return ⟨t, dec, backwards hw (stripLams_bad hl (noNormalForm Limb.Theory.Rates.safe (stripExtra_holds he (by
                  have hF : ∀ Γ, holds Γ (lam (iter (p + 1) (var 0) (lam z))) (1, 0) := fun Γ =>
                    finish p (fun r => a * r + b + 1) fun r => function fun s k => by
                      obtain ⟨v, mv, hv⟩ := evalNested_sound hsym (push (push Γ (some (C (r + 1) 0))) (some (C s k))) rfl rfl
                      have eq : v = takes (a * r + b + 1) s k := by
                        by_cases hk : a * r + (b + 1) ≤ k
                        · obtain ⟨_, e⟩ := hv.1 hk; rw [e, takes, ite_eq_left (by omega)]; simp [Nat.add_assoc]
                        · have hb := hv.2 (by omega); rw [takes, ite_eq_right (by omega)]; exact Prod.ext hb.1 (Nat.eq_zero_of_le_zero hb.2)
                      exact eq ▸ mv
                  rw [← hfg, hf, stripIter_eq hi]; exact use (hF initial) (hF initial)))))⟩
              else none
            | _ => none
          | _ => none
        else none
      | _ => none

def verifiedU (n : Nat) (pre : List Path) (lams extra : Nat) :
    Option (PLift (∃ t, readLid n = some t ∧ ¬ HasNormalForm t)) := do
  match dec : readLid n with
  | none => none
  | some t =>
    let ⟨v, hw⟩ ← walk t pre
    match hl : stripLams lams v with
    | none => none
    | some u => match he : stripExtra extra u with
      | none => none
      | some w =>
        if hu : evalU [] w = some (0, 0) then
          return ⟨t, dec, backwards hw (stripLams_bad hl (noNormalForm uSafe (uStripExtra he (evalU_sound hu initial (fun _ _ _ h => by simp at h)))))⟩
        else none

/-- Verify `U <lid> <pre|-> <lams> <extra>` or `N <lid> <pre|-> <lams> <extra> <p> <a> <b>`. -/
def checkLine (line : String) : Option {n : Nat // ∃ t, readLid n = some t ∧ ¬ HasNormalForm t} := do
  match line.trimAscii.toString.splitOn " " with
  | ["U", ns, pre, ls, es] =>
    let n ← ns.toNat?; let z ← verifiedU n (← parseSteps pre) (← ls.toNat?) (← es.toNat?); return ⟨n, z.down⟩
  | ["N", ns, pre, ls, es, ps, as, bs] =>
    let n ← ns.toNat?
    let z ← verifiedN n (← parseSteps pre) (← ls.toNat?) (← es.toNat?) (← ps.toNat?) (← as.toNat?) (← bs.toNat?)
    return ⟨n, z.down⟩
  | _ => none

#guard (checkLine "N 31818537 r 0 0 0 1 0").isSome
#guard (checkLine "U 154798569 r 0 0").isSome
#guard (checkLine "U 212155641 r 0 0").isSome
#guard (checkLine "U 260966889 r 0 0").isSome
#guard (checkLine "U 406948329 r 0 0").isSome
#guard (checkLine "U 488233449 r 0 0").isSome
#guard (checkLine "U 494868969 r 0 0").isSome
#guard (checkLine "N 21185 r 0 0 0 1 0").isNone
#guard (checkLine "U 21185 r 0 0").isNone

def audit (stream : IO.FS.Stream) (expected : Nat) : IO Unit := do
  let mut seen : Std.HashMap Nat Unit := {}
  let mut count := 0
  repeat
    let line ← stream.getLine
    if line.isEmpty then break
    if line.trimAscii.isEmpty then continue
    count := count + 1
    let some ⟨lid, _⟩ := checkLine line
      | throw (IO.userError s!"Unitary certificate rejected at line {count}")
    if seen.contains lid then
      throw (IO.userError s!"Duplicate unitary LID {lid} at line {count}")
    unless count ≤ expected do
      throw (IO.userError s!"Unitary count exceeded {expected} at line {count}")
    seen := seen.insert lid ()
  unless count == expected do
    throw (IO.userError s!"Expected {expected} unitary certs, read {count}")
  IO.println s!"Verified {count} unitary/nested-rate divergences"

end Limb.Theory.Unitaries
