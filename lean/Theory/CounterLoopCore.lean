import Verify
import Height
import Recurrence
import Theory.WordMachinesCore

/-!
`CounterLoopCore.lean` — Core pure-beta reduction, substitution, and Mode `S1`
(1-stack parametric unary counter with arbitrary peel context & passive argument)
for `Limb.Theory.CounterLoop`.

Zero `sorry`, zero `axiom`, zero `partial`, zero `native_decide`, standard Lean axioms
only (`[propext, Classical.choice, Quot.sound]`), 100% pure-beta (zero eta).
-/
namespace Limb.Theory.CounterLoop
open Limb.Trap Limb.Trap.Term Limb.Height Limb.Verify Limb.Recurrence
open Limb.Theory.WordMachines
open Limb.Theory.DecoratedChurch (parseBlc parseBlcAux)

-- ============================================================================
-- Section 1: Core Computable Reduction, Prefix Forcing, and Substitution Lemmas
-- ============================================================================

def loStep? : Term → Option Term
  | app (lam b) a => some (subst 0 a b)
  | app f a => match loStep? f with
    | some f' => some (app f' a)
    | none => match loStep? a with
      | some a' => some (app f a')
      | none => none
  | lam b => match loStep? b with
    | some b' => some (lam b')
    | none => none
  | var _ => none

theorem loStep?_sound {t u : Term} (h : loStep? t = some u) : Beta t u := by
  induction t generalizing u with
  | var _ => cases h
  | lam b ih =>
    simp only [loStep?] at h
    cases hb : loStep? b with
    | none => rw [hb] at h; cases h
    | some b' => rw [hb] at h; cases h; exact .body (ih hb)
  | app f a ihf iha =>
    cases f with
    | lam b => simp only [loStep?] at h; cases h; exact .root
    | var i =>
      simp only [loStep?] at h
      cases ha : loStep? a with
      | none => rw [ha] at h; cases h
      | some a' => rw [ha] at h; cases h; exact .right (iha ha)
    | app f1 f2 =>
      simp only [loStep?] at h
      cases hf : loStep? (app f1 f2) with
      | some f' => rw [hf] at h; cases h; exact .left (ihf hf)
      | none =>
        rw [hf] at h
        cases ha : loStep? a with
        | none => rw [ha] at h; cases h
        | some a' => rw [ha] at h; cases h; exact .right (iha ha)

def walkLo : Nat → Term → Option Term
  | 0, t => some t
  | k + 1, t => match loStep? t with | none => none | some u => walkLo k u

theorem walkLo_steps {k : Nat} {t u : Term} (h : walkLo k t = some u) : Steps t u := by
  induction k generalizing t with
  | zero => simp [walkLo] at h; subst h; exact .refl
  | succ k ih =>
    simp only [walkLo] at h
    cases hv : loStep? t with
    | none => rw [hv] at h; cases h
    | some v => rw [hv] at h; exact .next (loStep?_sound hv) (ih h)

def hasHeadPrefix (target : Term) : Term → Bool
  | var i => var i == target
  | lam b => lam b == target
  | app f a => (app f a == target) || hasHeadPrefix target f

theorem hasHeadPrefix_refl (t : Term) : hasHeadPrefix t t = true := by
  cases t <;> simp [hasHeadPrefix]

theorem hasHeadPrefix_force {target u : Term} (h : hasHeadPrefix target u = true) :
    HeadForce u target := by
  induction u with
  | var i =>
    simp only [hasHeadPrefix, beq_iff_eq] at h; rw [h]; exact .refl _
  | lam b =>
    simp only [hasHeadPrefix, beq_iff_eq] at h; rw [h]; exact .refl _
  | app f a ihf _ =>
    simp only [hasHeadPrefix, Bool.or_eq_true, beq_iff_eq] at h
    rcases h with heq | hf
    · rw [heq]; exact .refl _
    · exact (HeadForce.appL f a).trans (ihf hf)

theorem hasHeadPrefix_subst {target u : Term} (h : hasHeadPrefix target u = true)
    (k : Nat) (a : Term) : hasHeadPrefix (subst k a target) (subst k a u) = true := by
  induction u with
  | var i =>
    simp only [hasHeadPrefix, beq_iff_eq] at h; rw [h]; exact hasHeadPrefix_refl _
  | lam b =>
    simp only [hasHeadPrefix, beq_iff_eq] at h; rw [h]; exact hasHeadPrefix_refl _
  | app f b ihf _ =>
    simp only [hasHeadPrefix, Bool.or_eq_true, beq_iff_eq] at h
    rcases h with heq | hf
    · rw [heq]; exact hasHeadPrefix_refl _
    · simp only [subst, hasHeadPrefix, Bool.or_eq_true]
      exact .inr (ihf hf)

theorem closed_lift_eq {d k : Nat} {t : Term} (hle : d ≤ k) (h : closed d t = true) :
    lift k t = t := by
  induction t generalizing d k with
  | var i =>
    simp only [closed, decide_eq_true_eq] at h
    simp only [lift, show i < k by omega, ite_true]
  | lam b ih => exact congrArg lam (ih (Nat.succ_le_succ hle) h)
  | app f a ihf iha =>
    simp only [closed, Bool.and_eq_true] at h
    exact app_eq (ihf hle h.1) (iha hle h.2)

theorem subst_applyArgs (k : Nat) (a f : Term) (xs : List Term) :
    subst k a (applyArgs f xs) = applyArgs (subst k a f) (xs.map (subst k a)) := by
  induction xs generalizing f with
  | nil => rfl
  | cons x xs ih => exact ih (app f x)

theorem subst_subst_same (k : Nat) (t w x : Term) :
    subst k x (subst k w (lift (k + 1) t)) = subst k (subst k x w) t := by
  induction t generalizing k w x with
  | var i =>
    simp only [lift, subst]
    rcases Nat.lt_trichotomy i k with hlt | heq | hgt
    · simp [subst, hlt, show i < k + 1 by omega]
    · subst heq; simp
    · have h1 : ¬ (i < k + 1) := by omega
      have h2 : ¬ (i + 1 < k) := by omega
      have h3 : i + 1 ≠ k := by omega
      have h4 : ¬ (i < k) := by omega
      have h5 : i ≠ k := by omega
      simp [subst, h1, h2, h3, h4, h5]
  | lam b ih =>
    simp only [lift, subst]
    congr 1
    rw [ih (k + 1) (lift 0 w) (lift 0 x), ← lift_sub_lo w x (Nat.zero_le k)]
  | app f a ihf iha =>
    simp only [lift, subst]
    exact app_eq (ihf k w x) (iha k w x)

theorem subst_comm_wrap {k j : Nat} {w a : Term} (hlt : k < j)
    (hw : closed (k + 1) w = true) (ha : closed k a = true) (t : Term) :
    subst j a (subst k w (lift (k + 1) t)) = subst k w (lift (k + 1) (subst j a t)) := by
  rw [sub_sub (lift (k + 1) t) a w (Nat.le_of_lt hlt)]
  rw [closed_subst (by omega) hw, closed_lift_eq (Nat.le_refl k) ha]
  have h1 := lift_sub_lo t a (show k + 1 ≤ j by omega)
  rw [closed_lift_eq (Nat.le_succ k) ha] at h1
  rw [h1]

theorem subst_merge_var {k : Nat} {x : Term} (hx : closed k x = true) (q : Term) :
    subst k x (subst (k + 1) (var k) q) = subst k x (subst (k + 1) x q) := by
  induction q generalizing k x with
  | var i =>
    simp only [subst]
    rcases Nat.lt_trichotomy i (k + 1) with hlt | heq | hgt
    · simp [hlt]
    · subst heq
      simp only [Nat.lt_irrefl, ite_false, ite_true, subst]
      exact (closed_subst (Nat.le_refl k) hx).symm
    · simp [show ¬ (i < k + 1) by omega, show i ≠ k + 1 by omega]
  | lam b ih =>
    simp only [subst]
    have hlv : lift 0 (var k) = var (k + 1) := by simp [lift]
    rw [hlv]
    exact congrArg lam (ih (closed_lift_succ hx))
  | app f a ihf iha =>
    simp only [subst]
    exact app_eq (ihf hx) (iha hx)

def wrap (nl : Nat) (w0 x : Term) : Term := subst nl x w0

def wrapN (nl : Nat) (w0 : Term) : Nat → Term → Term
  | 0, x => x
  | n + 1, x => wrap nl w0 (wrapN nl w0 n x)

theorem wrapN_closed {nl : Nat} {w0 x : Term}
    (hw : closed (nl + 1) w0 = true) (hx : closed nl x = true) (n : Nat) :
    closed nl (wrapN nl w0 n x) = true := by
  induction n with
  | zero => exact hx
  | succ _ ih => exact closed_subst_drop hw ih

theorem wrapN_add (nl : Nat) (w0 : Term) (a b : Nat) (x : Term) :
    wrapN nl w0 (a + b) x = wrapN nl w0 a (wrapN nl w0 b x) := by
  induction a with
  | zero => simp [wrapN]
  | succ a ih =>
    rw [Nat.succ_add]
    exact congrArg (wrap nl w0) ih

def subst2 (nl : Nat) (x y t : Term) : Term := subst nl x (subst (nl + 1) y t)
def subst3 (nl : Nat) (c x y t : Term) : Term := subst nl c (subst (nl + 1) x (subst (nl + 2) y t))

theorem subst2_closed {nl : Nat} {x y t : Term}
    (hx : closed nl x = true) (hy : closed nl y = true) (ht : closed (nl + 2) t = true) :
    closed nl (subst2 nl x y t) = true :=
  closed_subst_drop (closed_subst_drop ht (closed_mono (Nat.le_succ nl) hy)) hx

theorem subst2_subst_base {nl : Nat} {b x y : Term}
    (hb : closed nl b = true) (hx : closed nl x = true) (hy : closed nl y = true) (q : Term) :
    subst2 nl x y (subst nl b q) = subst3 nl b x y q := by
  unfold subst2 subst3
  rw [sub_sub q y b (Nat.le_succ nl), closed_subst (Nat.le_succ nl) hb,
      closed_lift_eq (Nat.le_refl nl) hy]
  rw [sub_sub (subst (nl + 2) y q) x b (Nat.le_refl nl), closed_subst (Nat.le_refl nl) hb,
      closed_lift_eq (Nat.le_refl nl) hx]

def nextState (nl : Nat) (w0 yNext state0 : Term) : Term :=
  subst (nl + 1) yNext (subst nl (lift (nl + 1) w0) (lift (nl + 1) (lift (nl + 2) state0)))

theorem subst2_nextState {nl : Nat} {w0 yNext x y state0 : Term}
    (hw : closed (nl + 1) w0 = true) (hyn : closed (nl + 2) yNext = true)
    (hx : closed nl x = true) (hy : closed nl y = true) (hs : closed (nl + 2) state0 = true) :
    subst2 nl x y (nextState nl w0 yNext state0) =
      subst2 nl (wrap nl w0 x) (subst2 nl x y yNext) state0 := by
  induction state0 generalizing nl w0 yNext x y with
  | var i =>
    simp only [closed, decide_eq_true_eq] at hs
    unfold nextState subst2 wrap
    rcases Nat.lt_trichotomy i nl with hlt | heq | hgt
    · have h1 : i < nl + 2 := by omega
      have h2 : i < nl + 1 := by omega
      simp [lift, subst, hlt, h1, h2]
    · subst i
      have h1 : nl < nl + 2 := by omega
      have h2 : nl < nl + 1 := by omega
      simp only [lift, h1, h2, ite_true, subst, Nat.lt_irrefl, ite_false]
      rw [sub_lift, closed_subst (Nat.le_refl (nl + 1)) hw]
    · have hi : i = nl + 1 := by omega
      subst hi
      have h1 : nl + 1 < nl + 2 := by omega
      have h2 : ¬ (nl + 1 < nl + 1) := by omega
      have h3 : ¬ (nl + 2 < nl) := by omega
      have h4 : nl + 2 ≠ nl := by omega
      simp only [lift, h1, h2, ite_true, ite_false, subst, h3, h4, Nat.add_sub_cancel]
      have hcl : closed nl (subst2 nl x y yNext) = true := subst2_closed hx hy hyn
      exact (closed_subst (Nat.le_refl nl) hcl).symm
  | lam b ih =>
    have hnl : nextState nl w0 yNext (lam b) =
        lam (nextState (nl + 1) (lift 0 w0) (lift 0 yNext) b) := by
      simp only [nextState, lift, subst]
      congr 1
      rw [lift_lift w0 (Nat.zero_le (nl + 1))]
    rw [hnl]
    unfold subst2 wrap
    simp only [subst]
    congr 1
    have hw' : closed (nl + 1 + 1) (lift 0 w0) = true := closed_lift_succ hw
    have hyn' : closed (nl + 1 + 2) (lift 0 yNext) = true := closed_lift_succ hyn
    have hx' : closed (nl + 1) (lift 0 x) = true := closed_lift_succ hx
    have hy' : closed (nl + 1) (lift 0 y) = true := closed_lift_succ hy
    have hstep := ih hw' hyn' hx' hy' hs
    unfold subst2 wrap at hstep
    rw [hstep]
    have hliftW : subst (nl + 1) (lift 0 x) (lift 0 w0) = lift 0 (subst nl x w0) :=
      (lift_sub_lo w0 x (Nat.zero_le nl)).symm
    have hliftY : subst (nl + 1) (lift 0 x) (subst (nl + 2) (lift 0 y) (lift 0 yNext)) =
        lift 0 (subst nl x (subst (nl + 1) y yNext)) := by
      rw [← lift_sub_lo yNext y (Nat.zero_le (nl + 1)), ← lift_sub_lo _ x (Nat.zero_le nl)]
    rw [hliftW, hliftY]
  | app f a ihf iha =>
    simp only [closed, Bool.and_eq_true] at hs
    simp only [nextState, lift, subst, subst2] at ihf iha ⊢
    exact app_eq (ihf hw hyn hx hy hs.1) (iha hw hyn hx hy hs.2)

def parseOpenBlc (d : Nat) (bits : String) : Option Term := do
  let cs := bits.toList
  let (t, rest) ← parseBlcAux (cs.length + 1) cs d
  guard rest.isEmpty
  return t

def parseOpenBlcList (d : Nat) (s : String) : Option (List Term) :=
  if s == "-" then some []
  else (s.splitOn ";").mapM (parseOpenBlc d)

-- ============================================================================
-- Section 2: Mode `S1` — General 1-Stack Parametric Unary Counter (`Height.Stops`)
-- ============================================================================
namespace S1

structure Cert where
  nl : Nat
  cutH : Nat
  cutB : Nat
  n0 : Nat
  kUnfH : Nat
  kUnfL : Nat
  kPeel : Nat
  kFin : Nat
  w0 : Term
  base : Term
  y0 : Term
  state0 : Term
  peel0 : Term
  tail : List Term
  yNext : Term

def verify (t : Term) (c : Cert) : Bool :=
  if c.nl > 8 || c.cutH > 64 || c.cutB > 64 || c.n0 > 8 ||
     c.kUnfH == 0 || c.kUnfH > 32 || c.kUnfL > 32 || c.kPeel > 32 || c.kFin > 32 then false
  else if !(closed (c.nl + 1) c.w0 && closed c.nl c.base && closed c.nl c.y0 &&
            closed (c.nl + 2) c.state0 && closed (c.nl + 3) c.peel0 &&
            c.tail.all (closed (c.nl + 2)) && closed (c.nl + 2) c.yNext) then false
  else match walkHead c.cutH t with
  | none => false
  | some t1 => match stripLams c.nl t1 with
    | none => false
    | some body => match walkHead c.cutB body with
      | none => false
      | some uEntry =>
        let st0 := subst2 c.nl (wrapN c.nl c.w0 c.n0 c.base) c.y0 c.state0
        if !hasHeadPrefix st0 uEntry then false
        else match walkHead c.kUnfH c.state0 with
        | none => false
        | some u1 => match walkLo c.kUnfL u1 with
          | none => false
          | some u2 =>
            let peelAtX := subst (c.nl + 1) (var c.nl) c.peel0
            if !hasHeadPrefix (applyArgs peelAtX c.tail) u2 then false
            else if walkLo c.kPeel (subst c.nl c.w0 (lift (c.nl + 1) c.peel0)) != some c.peel0 then false
            else match walkLo c.kFin (applyArgs (subst c.nl c.base c.peel0) c.tail) with
            | none => false
            | some u3 => hasHeadPrefix (nextState c.nl c.w0 c.yNext c.state0) u3

theorem peel_iter {nl kPeel : Nat} {w0 base peel0 : Term}
    (hw : closed (nl + 1) w0 = true)
    (hpeel : walkLo kPeel (subst nl w0 (lift (nl + 1) peel0)) = some peel0)
    {x y : Term} (hx : closed nl x = true) (hy : closed nl y = true) (n : Nat) :
    Steps (subst3 nl (wrapN nl w0 n base) x y peel0) (subst3 nl base x y peel0) := by
  have h1 : Steps (subst nl w0 (lift (nl + 1) peel0)) peel0 := walkLo_steps hpeel
  have h2 := steps_subst (steps_subst h1 (nl + 2) y) (nl + 1) x
  rw [subst_comm_wrap (show nl < nl + 2 by omega) hw hy peel0] at h2
  rw [subst_comm_wrap (show nl < nl + 1 by omega) hw hx (subst (nl + 2) y peel0)] at h2
  induction n with
  | zero => exact .refl
  | succ n ih =>
    have hstep := steps_subst h2 nl (wrapN nl w0 n base)
    rw [subst_subst_same] at hstep
    exact hstep.trans ih

theorem verify_sound {t : Term} {c : Cert} (h : verify t c = true) : ¬ HasNormalForm t := by
  unfold verify at h
  split at h; · cases h
  rename_i hbounds
  have hkUnfPos : 0 < c.kUnfH := by
    cases hk : c.kUnfH with
    | zero => simp [hk] at hbounds
    | succ _ => exact Nat.zero_lt_succ _
  split at h; · cases h
  rename_i hcl_neg
  have hcl : (closed (c.nl + 1) c.w0 && closed c.nl c.base && closed c.nl c.y0 &&
      closed (c.nl + 2) c.state0 && closed (c.nl + 3) c.peel0 &&
      c.tail.all (closed (c.nl + 2)) && closed (c.nl + 2) c.yNext) = true := by
    cases hc : (closed (c.nl + 1) c.w0 && closed c.nl c.base && closed c.nl c.y0 &&
      closed (c.nl + 2) c.state0 && closed (c.nl + 3) c.peel0 &&
      c.tail.all (closed (c.nl + 2)) && closed (c.nl + 2) c.yNext) with
    | true => rfl
    | false => simp [hc] at hcl_neg
  simp only [Bool.and_eq_true] at hcl
  obtain ⟨⟨⟨⟨⟨⟨hw0, hbase⟩, hy0⟩, hst0⟩, hpeelCl⟩, _⟩, hyNext⟩ := hcl
  cases hcutH : walkHead c.cutH t with
  | none => simp only [hcutH] at h; cases h
  | some t1 =>
    simp only [hcutH] at h
    cases hsl : stripLams c.nl t1 with
    | none => simp only [hsl] at h; cases h
    | some body =>
      simp only [hsl] at h
      cases hcutB : walkHead c.cutB body with
      | none => simp only [hcutB] at h; cases h
      | some uEntry =>
        simp only [hcutB] at h
        split at h; · cases h
        rename_i hentry_neg
        have hentry : hasHeadPrefix (subst2 c.nl (wrapN c.nl c.w0 c.n0 c.base) c.y0 c.state0) uEntry = true := by
          cases he : hasHeadPrefix (subst2 c.nl (wrapN c.nl c.w0 c.n0 c.base) c.y0 c.state0) uEntry with
          | true => rfl | false => simp [he] at hentry_neg
        cases hunfH : walkHead c.kUnfH c.state0 with
        | none => simp only [hunfH] at h; cases h
        | some u1 =>
          simp only [hunfH] at h
          cases hunfL : walkLo c.kUnfL u1 with
          | none => simp only [hunfL] at h; cases h
          | some u2 =>
            simp only [hunfL] at h
            split at h; · cases h
            rename_i hunf_neg
            have hunfPref : hasHeadPrefix (applyArgs (subst (c.nl + 1) (var c.nl) c.peel0) c.tail) u2 = true := by
              cases he : hasHeadPrefix (applyArgs (subst (c.nl + 1) (var c.nl) c.peel0) c.tail) u2 with
              | true => rfl | false => simp [he] at hunf_neg
            split at h; · cases h
            rename_i hpeel_neg
            have hpeel : walkLo c.kPeel (subst c.nl c.w0 (lift (c.nl + 1) c.peel0)) = some c.peel0 := by
              cases hp : walkLo c.kPeel (subst c.nl c.w0 (lift (c.nl + 1) c.peel0)) with
              | none => simp [hp] at hpeel_neg
              | some p =>
                by_cases heq : p = c.peel0
                · subst heq; rfl
                · simp [hp, heq] at hpeel_neg
            cases hfin : walkLo c.kFin (applyArgs (subst c.nl c.base c.peel0) c.tail) with
            | none => simp only [hfin] at h; cases h
            | some u3 =>
              simp only [hfin] at h
              let St := { p : Nat × Term // closed c.nl p.2 = true }
              let P : St → Term := fun s => subst2 c.nl (wrapN c.nl c.w0 s.val.1 c.base) s.val.2 c.state0
              have hstep : ∀ s : St, ∃ s' : St, HeadStrict (P s) (P s') := by
                rintro ⟨⟨n, y⟩, hy⟩
                let x := wrapN c.nl c.w0 n c.base
                have hx : closed c.nl x = true := wrapN_closed hw0 hbase n
                let y' := subst2 c.nl x y c.yNext
                have hy' : closed c.nl y' = true := subst2_closed hx hy hyNext
                refine ⟨⟨(n + 1, y'), hy'⟩, ?_⟩
                have hhp : HeadPlus c.state0 u2 := by
                  obtain ⟨v, hv, sv⟩ := walkHead_plus hkUnfPos hunfH
                  exact ⟨v, hv, sv.trans (walkLo_steps hunfL)⟩
                have hhpSub : HeadPlus (subst2 c.nl x y c.state0) (subst2 c.nl x y u2) :=
                  headPlus_subst (headPlus_subst hhp (c.nl + 1) y) c.nl x
                have hpref1 : HeadForce (subst2 c.nl x y u2)
                    (subst2 c.nl x y (applyArgs (subst (c.nl + 1) (var c.nl) c.peel0) c.tail)) :=
                  hasHeadPrefix_force (hasHeadPrefix_subst (hasHeadPrefix_subst hunfPref (c.nl + 1) y) c.nl x)
                have hs1 : HeadStrict (P ⟨(n, y), hy⟩)
                    (applyArgs (subst3 c.nl x x y c.peel0) (c.tail.map (subst2 c.nl x y))) := by
                  have heqTail : subst2 c.nl x y (applyArgs (subst (c.nl + 1) (var c.nl) c.peel0) c.tail) =
                      applyArgs (subst3 c.nl x x y c.peel0) (c.tail.map (subst2 c.nl x y)) := by
                    unfold subst2 subst3
                    rw [subst_applyArgs, subst_applyArgs, List.map_map]
                    congr 1
                    rw [sub_sub c.peel0 y (var c.nl) (Nat.le_refl (c.nl + 1))]
                    simp only [subst, show c.nl < c.nl + 1 by omega, ite_true]
                    rw [closed_lift_eq (Nat.le_succ c.nl) hy]
                    exact subst_merge_var hx (subst (c.nl + 2) y c.peel0)
                  rw [← heqTail]
                  exact hhpSub.headStrict.trans_force hpref1
                have hs2 : Steps (applyArgs (subst3 c.nl x x y c.peel0) (c.tail.map (subst2 c.nl x y)))
                    (applyArgs (subst3 c.nl c.base x y c.peel0) (c.tail.map (subst2 c.nl x y))) :=
                  steps_applyArgs (peel_iter hw0 hpeel hx hy n) _
                have hfinSteps : Steps (subst2 c.nl x y (applyArgs (subst c.nl c.base c.peel0) c.tail))
                    (subst2 c.nl x y u3) :=
                  steps_subst (steps_subst (walkLo_steps hfin) (c.nl + 1) y) c.nl x
                have heqFin : subst2 c.nl x y (applyArgs (subst c.nl c.base c.peel0) c.tail) =
                    applyArgs (subst3 c.nl c.base x y c.peel0) (c.tail.map (subst2 c.nl x y)) := by
                  unfold subst2
                  rw [subst_applyArgs, subst_applyArgs, List.map_map]
                  congr 1
                  exact subst2_subst_base hbase hx hy c.peel0
                rw [heqFin] at hfinSteps
                have hpref3 : HeadForce (subst2 c.nl x y u3)
                    (subst2 c.nl x y (nextState c.nl c.w0 c.yNext c.state0)) :=
                  hasHeadPrefix_force (hasHeadPrefix_subst (hasHeadPrefix_subst h (c.nl + 1) y) c.nl x)
                have heqNext : subst2 c.nl x y (nextState c.nl c.w0 c.yNext c.state0) =
                    P ⟨(n + 1, y'), hy'⟩ := by
                  simpa [P, x, y', wrapN] using subst2_nextState hw0 hyNext hx hy hst0
                rw [heqNext] at hpref3
                exact hs1.trans_force ((HeadForce.of_steps (hs2.trans hfinSteps)).trans hpref3)
              have hno : NoStops (P ⟨(c.n0, c.y0), hy0⟩) :=
                HeadStrict.noStops_chain P hstep ⟨(c.n0, c.y0), hy0⟩
              have hbody : NoStops body :=
                ((HeadForce.of_steps (walkHead_steps hcutB)).trans (hasHeadPrefix_force hentry)).noStops hno
              exact backwards (walkHead_steps hcutH) (stripLams_noNormalForm hsl hbody.noNormalForm)

end S1

-- ============================================================================
-- Section 3: Simultaneous Closed-Term Substitution Helpers (for Mode `S2`)
-- ============================================================================

def substListAux : Nat → List Term → Term → Term
  | _, [], t => t
  | idx, a :: as, t => subst idx a (substListAux (idx + 1) as t)

def substList (as : List Term) (t : Term) : Term := substListAux 0 as t

theorem substListAux_closed {idx : Nat} {t : Term} (ht : closed idx t = true) :
    ∀ as, substListAux idx as t = t
  | [] => rfl
  | a :: as => by
    simp only [substListAux]
    rw [substListAux_closed (closed_mono (Nat.le_succ idx) ht) as, closed_subst (Nat.le_refl idx) ht]

theorem substListAux_applyArgs (idx : Nat) (as : List Term) (f : Term) (xs : List Term) :
    substListAux idx as (applyArgs f xs) =
      applyArgs (substListAux idx as f) (xs.map (substListAux idx as)) := by
  induction as generalizing idx f xs with
  | nil => simp [substListAux]
  | cons a as ih =>
    simp only [substListAux, ih (idx + 1) f xs, subst_applyArgs, List.map_map]
    rfl

theorem subst_wrapN {w0 : Term} (hw : closed 1 w0 = true) (idx : Nat) (a : Term) :
    ∀ d t, subst idx a (wrapN 0 w0 d t) = wrapN 0 w0 d (subst idx a t)
  | 0, _ => rfl
  | d + 1, t => by
    simp only [wrapN, wrap]
    rw [sub_sub w0 a _ (Nat.zero_le idx), closed_subst (by omega) hw, subst_wrapN hw idx a d t]

theorem substListAux_wrapN {w0 : Term} (hw : closed 1 w0 = true) :
    ∀ idx as d t, substListAux idx as (wrapN 0 w0 d t) = wrapN 0 w0 d (substListAux idx as t)
  | _, [], _, _ => rfl
  | idx, a :: as, d, t => by
    simp only [substListAux]
    rw [substListAux_wrapN hw (idx + 1) as d t, subst_wrapN hw idx a d]

theorem headPlus_substListAux {t u : Term} (h : HeadPlus t u) :
    ∀ idx as, HeadPlus (substListAux idx as t) (substListAux idx as u)
  | _, [] => h
  | idx, a :: as => headPlus_subst (headPlus_substListAux h (idx + 1) as) idx a

def varList : Nat → Nat → List Term
  | _, 0 => []
  | s, n + 1 => var s :: varList (s + 1) n

theorem substListAux_varList :
    ∀ idx as, (∀ x ∈ as, closed 0 x = true) →
      (varList idx as.length).map (substListAux idx as) = as
  | _, [], _ => rfl
  | idx, a :: as, hcl => by
    have has : ∀ x ∈ as, closed 0 x = true := fun x hx => hcl x (by simp [hx])
    simp only [List.length_cons, varList, List.map_cons]
    congr 1
    · simp only [substListAux]
      rw [substListAux_closed (by simp [closed] : closed (idx + 1) (var idx) = true) as]
      simp [subst]
    · have hrec := substListAux_varList (idx + 1) as has
      have hmap : (varList (idx + 1) as.length).map (substListAux idx (a :: as)) =
          ((varList (idx + 1) as.length).map (substListAux (idx + 1) as)).map (subst idx a) := by
        rw [List.map_map]; rfl
      rw [hmap, hrec]
      clear hrec hmap hcl
      induction as with
      | nil => rfl
      | cons b bs ih =>
        simp only [List.map_cons]
        rw [closed_subst (Nat.zero_le idx) (has b (by simp)),
            ih (fun x hx => has x (by simp [hx]))]

theorem substListAux_getElem? :
    ∀ idx as i, (∀ x ∈ as, closed 0 x = true) →
      match as[i]? with
      | some v => substListAux idx as (var (idx + i)) = v
      | none => True
  | _, [], _, _ => trivial
  | idx, a :: as, 0, _ => by
    simp only [List.getElem?_cons_zero, Nat.add_zero, substListAux]
    rw [substListAux_closed (by simp [closed] : closed (idx + 1) (var idx) = true) as]
    simp [subst]
  | idx, a :: as, i + 1, hcl => by
    have has : ∀ x ∈ as, closed 0 x = true := fun x hx => hcl x (by simp [hx])
    simp only [List.getElem?_cons_succ]
    have hrec := substListAux_getElem? (idx + 1) as i has
    cases hget : as[i]? with
    | none => trivial
    | some v =>
      rw [hget] at hrec
      have hv : closed 0 v = true := has v (List.mem_of_getElem? hget)
      simp only [substListAux]
      rw [show idx + (i + 1) = (idx + 1) + i by omega, hrec, closed_subst (Nat.zero_le idx) hv]

end Limb.Theory.CounterLoop
