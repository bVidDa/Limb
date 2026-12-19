import Theory.CounterLoopCore

/-!
`CounterLoop.lean` — Pure-Beta General Parametric Unary-Counter Recurrence Verifier
(wire tag `BCL`).

Combines:
- Mode `S1` (in `CounterLoopCore.lean`): 1-stack parametric unary counter with arbitrary
  peel context `peel0` and passive argument `y`.
- Mode `S2`: multi-phase 2-stack symmetric-peel unary counter (`HeadRule` + `WrapRule`
  + `Peel` script over `W^(k * n + d) base` spine atoms).

Zero `sorry`, zero `axiom`, zero `partial`, zero `native_decide`, standard Lean axioms
only (`[propext, Classical.choice, Quot.sound]`), 100% pure-beta (zero eta).
-/
namespace Limb.Theory.CounterLoop
open Limb.Trap Limb.Trap.Term Limb.Height Limb.Verify Limb.Recurrence
open Limb.Theory.WordMachines
open Limb.Theory.DecoratedChurch (parseBlc)

-- ============================================================================
-- Section 1: Mode `S2` — Multi-Phase Symmetric-Peel Unary Counter (`Height.Stops`)
-- ============================================================================
namespace S2

structure Atom where
  k : Nat
  d : Nat
  base : Term
  deriving DecidableEq

inductive OutSpec where
  | const (t : Term)
  | arg (idx : Nat) (addD : Nat)
  deriving DecidableEq

inductive Op where
  | headRule (arity kStep : Nat) (out : List OutSpec)
  | wrapRule (arity kStep : Nat) (out : List OutSpec)
  | peel (dk dd : Nat)

structure Cert where
  cut : Nat
  swap : Bool
  kPeel : Nat
  w0 : Term
  init : List Atom
  ops : List Op

def denoteAtom (w0 : Term) (n : Nat) (a : Atom) : Term :=
  wrapN 0 w0 (a.k * n + a.d) a.base

def denoteSpine (w0 : Term) (n : Nat) : List Atom → Term
  | [] => var 0
  | a :: rest => applyArgs (denoteAtom w0 n a) (rest.map (denoteAtom w0 n))

theorem denoteAtom_closed {w0 : Term} (hw : closed 1 w0 = true) (n : Nat) {a : Atom}
    (ha : closed 0 a.base = true) : closed 0 (denoteAtom w0 n a) = true :=
  wrapN_closed hw ha _

def outTerm (w0 : Term) : OutSpec → Term
  | .const t => t
  | .arg idx addD => wrapN 0 w0 addD (var idx)

def outSpine (w0 : Term) : List OutSpec → Option Term
  | [] => none
  | o :: rest => some (applyArgs (outTerm w0 o) (rest.map (outTerm w0)))

def instOut (args : List Atom) : OutSpec → Option Atom
  | .const t => if closed 0 t then some ⟨0, 0, t⟩ else none
  | .arg idx addD =>
    match args[idx]? with
    | some a => some ⟨a.k, a.d + addD, a.base⟩
    | none => none

theorem instOut_denote {w0 : Term} (hw : closed 1 w0 = true) (n : Nat)
    {args : List Atom} (hargs : ∀ a ∈ args, closed 0 a.base = true)
    {o : OutSpec} {a' : Atom} (hi : instOut args o = some a') :
    closed 0 a'.base = true ∧
    substList (args.map (denoteAtom w0 n)) (outTerm w0 o) = denoteAtom w0 n a' := by
  have hdenCl : ∀ x ∈ args.map (denoteAtom w0 n), closed 0 x = true := by
    intro x hx
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
    exact denoteAtom_closed hw n (hargs a ha)
  cases o with
  | const t =>
    simp only [instOut] at hi
    split at hi
    · rename_i ht; cases hi
      refine ⟨ht, ?_⟩
      simpa [denoteAtom, wrapN, outTerm, substList] using
        substListAux_closed ht (args.map (denoteAtom w0 n))
    · cases hi
  | arg idx addD =>
    simp only [instOut] at hi
    cases hg : args[idx]? with
    | none => rw [hg] at hi; cases hi
    | some a =>
      rw [hg] at hi; cases hi
      refine ⟨hargs a (List.mem_of_getElem? hg), ?_⟩
      simp only [outTerm, substList]
      rw [substListAux_wrapN hw 0 _ addD]
      have hget := substListAux_getElem? 0 (args.map (denoteAtom w0 n)) idx hdenCl
      have hgm : (args.map (denoteAtom w0 n))[idx]? = some (denoteAtom w0 n a) := by
        rw [List.getElem?_map, hg]; rfl
      rw [hgm, Nat.zero_add] at hget
      rw [hget]
      simp only [denoteAtom]
      rw [← wrapN_add, Nat.add_comm addD (a.k * n + a.d), Nat.add_assoc]

theorem mapM_instOut_denote {w0 : Term} (hw : closed 1 w0 = true) (n : Nat)
    {args : List Atom} (hargs : ∀ a ∈ args, closed 0 a.base = true)
    {outs : List OutSpec} {res : List Atom} (hm : outs.mapM (instOut args) = some res) :
    (∀ a ∈ res, closed 0 a.base = true) ∧
    outs.map (fun o => substList (args.map (denoteAtom w0 n)) (outTerm w0 o)) =
      res.map (denoteAtom w0 n) := by
  induction outs generalizing res with
  | nil =>
    simp only [List.mapM_nil, pure, Option.some.injEq] at hm
    subst hm
    exact ⟨(fun _ h => nomatch h), rfl⟩
  | cons o os ih =>
    simp only [List.mapM_cons, Bind.bind] at hm
    cases hi : instOut args o with
    | none => rw [hi] at hm; cases hm
    | some a' =>
      rw [hi] at hm
      cases hms : os.mapM (instOut args) with
      | none => rw [hms] at hm; cases hm
      | some rest =>
        rw [hms] at hm
        simp only [Option.bind_some, pure, Option.some.injEq] at hm
        subst hm
        obtain ⟨hcl1, hd1⟩ := instOut_denote hw n hargs hi
        obtain ⟨hcl2, hd2⟩ := ih hms
        refine ⟨?_, ?_⟩
        · intro x hx
          simp only [List.mem_cons] at hx
          rcases hx with rfl | hx
          · exact hcl1
          · exact hcl2 x hx
        · simp only [List.map_cons, hd1, hd2]

def peelTarget (swap : Bool) : Term :=
  if swap then app (var 1) (var 0) else app (var 0) (var 1)

theorem peel2_step {w0 : Term} {kPeel : Nat} {swap : Bool}
    (hw : closed 1 w0 = true)
    (hp : walkLo kPeel (app w0 (subst 0 (var 1) w0)) = some (peelTarget swap))
    {a b : Term} (_ha : closed 0 a = true) (hb : closed 0 b = true) :
    Steps (app (wrap 0 w0 a) (wrap 0 w0 b)) (if swap then app b a else app a b) := by
  have s := steps_subst (steps_subst (walkLo_steps hp) 1 b) 0 a
  have h1 : subst 0 a (subst 1 b w0) = wrap 0 w0 a := by
    rw [closed_subst (Nat.le_refl 1) hw]; rfl
  have h2 : subst 0 a (subst 1 b (subst 0 (var 1) w0)) = wrap 0 w0 b := by
    rw [sub_sub w0 b (var 1) (Nat.zero_le 1), closed_subst (by omega) hw]
    simp only [subst, show ¬ (1 < 1) by omega, ite_false, ite_true]
    exact closed_subst (Nat.le_refl 0) (closed_subst_drop hw hb)
  simp only [subst] at s
  rw [h1, h2] at s
  cases swap with
  | false =>
    simp only [peelTarget, Bool.false_eq_true, ↓reduceIte, subst, Nat.lt_irrefl,
      show 0 < 1 by omega, closed_subst (Nat.le_refl 0) hb] at s
    exact s
  | true =>
    simp only [peelTarget, ↓reduceIte, subst, Nat.lt_irrefl,
      show 0 < 1 by omega, closed_subst (Nat.le_refl 0) hb] at s
    exact s

theorem peel2_iter_noswap {w0 : Term} {kPeel : Nat} (hw : closed 1 w0 = true)
    (hp : walkLo kPeel (app w0 (subst 0 (var 1) w0)) = some (peelTarget false)) :
    ∀ m a b, closed 0 a = true → closed 0 b = true →
      Steps (app (wrapN 0 w0 m a) (wrapN 0 w0 m b)) (app a b)
  | 0, _, _, _, _ => .refl
  | m + 1, a, b, ha, hb =>
    (peel2_step hw (swap := false) hp (wrapN_closed hw ha m) (wrapN_closed hw hb m)).trans
      (peel2_iter_noswap hw hp m a b ha hb)

theorem peel2_iter_even {w0 : Term} {kPeel : Nat} (hw : closed 1 w0 = true)
    (hp : walkLo kPeel (app w0 (subst 0 (var 1) w0)) = some (peelTarget true)) :
    ∀ m a b, closed 0 a = true → closed 0 b = true →
      Steps (app (wrapN 0 w0 (2 * m) a) (wrapN 0 w0 (2 * m) b)) (app a b)
  | 0, _, _, _, _ => .refl
  | m + 1, a, b, ha, hb => by
    rw [Nat.mul_succ, show 2 * m + 2 = (2 * m + 1) + 1 by omega]
    have s1 := peel2_step hw (swap := true) hp (wrapN_closed hw ha (2 * m + 1)) (wrapN_closed hw hb (2 * m + 1))
    have s2 := peel2_step hw (swap := true) hp (wrapN_closed hw hb (2 * m)) (wrapN_closed hw ha (2 * m))
    exact s1.trans (s2.trans (peel2_iter_even hw hp m a b ha hb))

def stepOp (w0 : Term) (swap : Bool) (sp : List Atom) : Op → Option (List Atom × Bool)
  | .headRule arity kStep outs =>
    if kStep == 0 || kStep > 32 || arity > 8 || outs.isEmpty then none
    else match sp with
    | f :: rest =>
      if f.k == 0 && f.d == 0 && rest.length ≥ arity then
        let args := rest.take arity
        let tail := rest.drop arity
        match walkHead kStep (applyArgs f.base (varList 0 arity)), outSpine w0 outs with
        | some rhs, some expected =>
          if rhs == expected then
            (outs.mapM (instOut args)).map (fun nh => (nh ++ tail, true))
          else none
        | _, _ => none
      else none
    | [] => none
  | .wrapRule arity kStep outs =>
    if kStep == 0 || kStep > 32 || arity > 8 || outs.isEmpty then none
    else match sp with
    | h :: rest =>
      if h.d ≥ 1 && rest.length ≥ arity then
        let inner : Atom := ⟨h.k, h.d - 1, h.base⟩
        let args := inner :: rest.take arity
        let tail := rest.drop arity
        match walkHead kStep (applyArgs w0 (varList 1 arity)), outSpine w0 outs with
        | some rhs, some expected =>
          if rhs == expected then
            (outs.mapM (instOut args)).map (fun nh => (nh ++ tail, true))
          else none
        | _, _ => none
      else none
    | [] => none
  | .peel dk dd =>
    match sp with
    | a0 :: a1 :: rest =>
      if dk ≤ a0.k && dk ≤ a1.k && dd ≤ a0.d && dd ≤ a1.d then
        if swap then
          if dk == 0 && dd == 1 then
            some (⟨a1.k, a1.d - 1, a1.base⟩ :: ⟨a0.k, a0.d - 1, a0.base⟩ :: rest, false)
          else if dk % 2 == 0 && dd % 2 == 0 then
            some (⟨a0.k - dk, a0.d - dd, a0.base⟩ :: ⟨a1.k - dk, a1.d - dd, a1.base⟩ :: rest, false)
          else none
        else
          some (⟨a0.k - dk, a0.d - dd, a0.base⟩ :: ⟨a1.k - dk, a1.d - dd, a1.base⟩ :: rest, false)
      else none
    | _ => none

theorem stepOp_sound {w0 : Term} {swap : Bool} {kPeel : Nat}
    (hw : closed 1 w0 = true)
    (hpeel : walkLo kPeel (app w0 (subst 0 (var 1) w0)) = some (peelTarget swap))
    (n : Nat) {sp sp' : List Atom} {strict : Bool} {op : Op}
    (hcl : ∀ a ∈ sp, closed 0 a.base = true)
    (hstep : stepOp w0 swap sp op = some (sp', strict)) :
    (∀ a ∈ sp', closed 0 a.base = true) ∧
    (if strict then HeadStrict (denoteSpine w0 n sp) (denoteSpine w0 n sp')
     else HeadForce (denoteSpine w0 n sp) (denoteSpine w0 n sp')) := by
  cases op with
  | headRule arity kStep outs =>
    simp only [stepOp] at hstep
    split at hstep; · cases hstep
    rename_i hbounds
    have hkPos : 0 < kStep := by cases kStep with | zero => simp at hbounds | succ _ => exact Nat.zero_lt_succ _
    cases sp with
    | nil => cases hstep
    | cons f rest =>
      simp only [] at hstep
      split at hstep; ·
        rename_i hok
        simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hok
        obtain ⟨⟨hfk, hfd⟩, hlen⟩ := hok
        cases hwalk : walkHead kStep (applyArgs f.base (varList 0 arity)) with
        | none => simp only [hwalk] at hstep; cases hstep
        | some rhs =>
          cases hout : outSpine w0 outs with
          | none => simp only [hwalk, hout] at hstep; cases hstep
          | some expected =>
            simp only [hwalk, hout] at hstep
            split at hstep; ·
              rename_i heq; simp only [beq_iff_eq] at heq; subst heq
              cases hinst : outs.mapM (instOut (rest.take arity)) with
              | none => simp only [hinst] at hstep; cases hstep
              | some nh =>
                simp only [hinst, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hstep
                obtain ⟨rfl, rfl⟩ := hstep
                have hrestCl : ∀ a ∈ rest, closed 0 a.base = true := fun a ha => hcl a (by simp [ha])
                have hargsCl : ∀ a ∈ rest.take arity, closed 0 a.base = true :=
                  fun a ha => hrestCl a (List.mem_of_mem_take ha)
                have htailCl : ∀ a ∈ rest.drop arity, closed 0 a.base = true :=
                  fun a ha => hrestCl a (List.mem_of_mem_drop ha)
                obtain ⟨hnhCl, hnhDen⟩ := mapM_instOut_denote hw n hargsCl hinst
                refine ⟨fun a ha => ?_, ?_⟩
                · rcases List.mem_append.mp ha with h1 | h2
                  · exact hnhCl a h1
                  · exact htailCl a h2
                · simp only [↓reduceIte]
                  cases outs with
                  | nil => simp [outSpine] at hout
                  | cons o os =>
                    cases nh with
                    | nil => simp at hnhDen
                    | cons a' nh' =>
                      simp only [outSpine, Option.some.injEq] at hout; subst hout
                      simp only [List.map_cons, List.cons.injEq] at hnhDen
                      obtain ⟨hhead, hrest⟩ := hnhDen
                      have hargsLen : (rest.take arity).length = arity := List.length_take_of_le hlen
                      have hhp := headPlus_substListAux (walkHead_plus hkPos hwalk) 0 ((rest.take arity).map (denoteAtom w0 n))
                      have hdenCl : ∀ x ∈ (rest.take arity).map (denoteAtom w0 n), closed 0 x = true := by
                        intro x hx; obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
                        exact denoteAtom_closed hw n (hargsCl a ha)
                      have hfCl : closed 0 f.base = true := hcl f (by simp)
                      have hvl : (varList 0 arity).map (substListAux 0 ((rest.take arity).map (denoteAtom w0 n))) =
                          (rest.take arity).map (denoteAtom w0 n) := by
                        have hlen' : ((rest.take arity).map (denoteAtom w0 n)).length = arity := by
                          rw [List.length_map, hargsLen]
                        have hsub := substListAux_varList 0 ((rest.take arity).map (denoteAtom w0 n)) hdenCl
                        rw [hlen'] at hsub
                        exact hsub
                      rw [substListAux_applyArgs, substListAux_closed hfCl, hvl,
                          substListAux_applyArgs, List.map_map] at hhp
                      have hhp2 := hhp.applyArgs ((rest.drop arity).map (denoteAtom w0 n))
                      have hlhs : denoteSpine w0 n (f :: rest) =
                          applyArgs (applyArgs f.base ((rest.take arity).map (denoteAtom w0 n)))
                            ((rest.drop arity).map (denoteAtom w0 n)) := by
                        simp only [denoteSpine, denoteAtom, hfk, hfd, Nat.zero_mul, Nat.add_zero, wrapN]
                        rw [← applyArgs_append, ← List.map_append, List.take_append_drop]
                      have hrhs : denoteSpine w0 n ((a' :: nh') ++ rest.drop arity) =
                          applyArgs (applyArgs (substList ((rest.take arity).map (denoteAtom w0 n)) (outTerm w0 o))
                            (os.map (substListAux 0 ((rest.take arity).map (denoteAtom w0 n)) ∘ outTerm w0)))
                            ((rest.drop arity).map (denoteAtom w0 n)) := by
                        simp only [List.cons_append, denoteSpine, List.map_append, applyArgs_append]
                        rw [hhead, ← hrest]; rfl
                      rw [hlhs, hrhs]
                      exact hhp2.headStrict
            · cases hstep
      · cases hstep
  | wrapRule arity kStep outs =>
    simp only [stepOp] at hstep
    split at hstep; · cases hstep
    rename_i hbounds
    have hkPos : 0 < kStep := by cases kStep with | zero => simp at hbounds | succ _ => exact Nat.zero_lt_succ _
    cases sp with
    | nil => cases hstep
    | cons h rest =>
      simp only [] at hstep
      split at hstep; ·
        rename_i hok
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
        obtain ⟨hhd, hlen⟩ := hok
        cases hwalk : walkHead kStep (applyArgs w0 (varList 1 arity)) with
        | none => simp only [hwalk] at hstep; cases hstep
        | some rhs =>
          cases hout : outSpine w0 outs with
          | none => simp only [hwalk, hout] at hstep; cases hstep
          | some expected =>
            simp only [hwalk, hout] at hstep
            split at hstep; ·
              rename_i heq; simp only [beq_iff_eq] at heq; subst heq
              let inner : Atom := ⟨h.k, h.d - 1, h.base⟩
              let args := inner :: rest.take arity
              cases hinst : outs.mapM (instOut (⟨h.k, h.d - 1, h.base⟩ :: rest.take arity)) with
              | none => simp only [hinst] at hstep; cases hstep
              | some nh =>
                simp only [hinst, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hstep
                obtain ⟨rfl, rfl⟩ := hstep
                change outs.mapM (instOut args) = some nh at hinst
                have hhCl : closed 0 h.base = true := hcl h (by simp)
                have hrestCl : ∀ a ∈ rest, closed 0 a.base = true := fun a ha => hcl a (by simp [ha])
                have hargsCl : ∀ a ∈ args, closed 0 a.base = true := by
                  intro a ha
                  change a ∈ inner :: rest.take arity at ha
                  rcases List.mem_cons.mp ha with rfl | ha'
                  · exact hhCl
                  · exact hrestCl a (List.mem_of_mem_take ha')
                have htailCl : ∀ a ∈ rest.drop arity, closed 0 a.base = true :=
                  fun a ha => hrestCl a (List.mem_of_mem_drop ha)
                obtain ⟨hnhCl, hnhDen⟩ := mapM_instOut_denote hw n hargsCl hinst
                refine ⟨fun a ha => ?_, ?_⟩
                · rcases List.mem_append.mp ha with h1 | h2
                  · exact hnhCl a h1
                  · exact htailCl a h2
                · simp only [↓reduceIte]
                  cases outs with
                  | nil => simp [outSpine] at hout
                  | cons o os =>
                    cases nh with
                    | nil => simp at hnhDen
                    | cons a' nh' =>
                      simp only [outSpine, Option.some.injEq] at hout; subst hout
                      simp only [List.map_cons, List.cons.injEq] at hnhDen
                      obtain ⟨hhead, hrest⟩ := hnhDen
                      have hargsLen : (rest.take arity).length = arity := List.length_take_of_le hlen
                      have hhp := headPlus_substListAux (walkHead_plus hkPos hwalk) 0 (args.map (denoteAtom w0 n))
                      have hdenCl : ∀ x ∈ (rest.take arity).map (denoteAtom w0 n), closed 0 x = true := by
                        intro x hx; obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
                        exact denoteAtom_closed hw n (hrestCl a (List.mem_of_mem_take ha))
                      have hwSub : substListAux 0 (args.map (denoteAtom w0 n)) w0 = denoteAtom w0 n h := by
                        simp only [args, List.map_cons, substListAux]
                        rw [substListAux_closed hw]
                        show wrap 0 w0 (wrapN 0 w0 (h.k * n + (h.d - 1)) h.base) = wrapN 0 w0 (h.k * n + h.d) h.base
                        have heqD : h.k * n + h.d = (h.k * n + (h.d - 1)) + 1 := by omega
                        rw [heqD]; rfl
                      have hvl : (varList 1 arity).map (substListAux 0 (args.map (denoteAtom w0 n))) =
                          (rest.take arity).map (denoteAtom w0 n) := by
                        have hlen' : ((rest.take arity).map (denoteAtom w0 n)).length = arity := by
                          rw [List.length_map, hargsLen]
                        have h1 := substListAux_varList 1 ((rest.take arity).map (denoteAtom w0 n)) hdenCl
                        rw [hlen'] at h1
                        have hmap : (varList 1 arity).map
                              (substListAux 0 (args.map (denoteAtom w0 n))) =
                            ((varList 1 arity).map
                              (substListAux 1 ((rest.take arity).map (denoteAtom w0 n)))).map
                              (subst 0 (denoteAtom w0 n inner)) := by
                          rw [List.map_map]; rfl
                        rw [hmap, h1]
                        clear h1 hmap hlen'
                        generalize (rest.take arity).map (denoteAtom w0 n) = xs at hdenCl
                        induction xs with
                        | nil => rfl
                        | cons b bs ih =>
                          simp only [List.map_cons]
                          rw [closed_subst (Nat.le_refl 0) (hdenCl b (by simp)),
                              ih (fun x hx => hdenCl x (by simp [hx]))]
                      rw [substListAux_applyArgs, hwSub, hvl,
                          substListAux_applyArgs, List.map_map] at hhp
                      have hhp2 := hhp.applyArgs ((rest.drop arity).map (denoteAtom w0 n))
                      have hlhs : denoteSpine w0 n (h :: rest) =
                          applyArgs (applyArgs (denoteAtom w0 n h) ((rest.take arity).map (denoteAtom w0 n)))
                            ((rest.drop arity).map (denoteAtom w0 n)) := by
                        simp only [denoteSpine]
                        rw [← applyArgs_append, ← List.map_append, List.take_append_drop]
                      have hrhs : denoteSpine w0 n ((a' :: nh') ++ rest.drop arity) =
                          applyArgs (applyArgs (substList (args.map (denoteAtom w0 n)) (outTerm w0 o))
                            (os.map (substListAux 0 (args.map (denoteAtom w0 n)) ∘ outTerm w0)))
                            ((rest.drop arity).map (denoteAtom w0 n)) := by
                        simp only [List.cons_append, denoteSpine, List.map_append, applyArgs_append]
                        rw [hhead, ← hrest]; rfl
                      rw [hlhs, hrhs]
                      exact hhp2.headStrict
            · cases hstep
      · cases hstep
  | peel dk dd =>
    simp only [stepOp] at hstep
    cases sp with
    | nil => cases hstep
    | cons a0 r0 =>
      cases r0 with
      | nil => cases hstep
      | cons a1 rest =>
        simp only [] at hstep
        split at hstep; ·
          rename_i hle
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hle
          obtain ⟨⟨⟨hk0, hk1⟩, hd0⟩, hd1⟩ := hle
          have ha0 : closed 0 a0.base = true := hcl a0 (by simp)
          have ha1 : closed 0 a1.base = true := hcl a1 (by simp)
          have hrest : ∀ a ∈ rest, closed 0 a.base = true := fun a ha => hcl a (by simp [ha])
          cases swap with
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hstep
            obtain ⟨rfl, rfl⟩ := hstep
            refine ⟨fun a ha => ?_, ?_⟩
            · simp only [List.mem_cons] at ha
              rcases ha with rfl | rfl | hr
              · exact ha0
              · exact ha1
              · exact hrest a hr
            · simp only [Bool.false_eq_true, ↓reduceIte]
              have heq0 : a0.k * n + a0.d = (dk * n + dd) + ((a0.k - dk) * n + (a0.d - dd)) := by
                have := Nat.mul_le_mul_right n hk0
                rw [Nat.sub_mul]; omega
              have heq1 : a1.k * n + a1.d = (dk * n + dd) + ((a1.k - dk) * n + (a1.d - dd)) := by
                have := Nat.mul_le_mul_right n hk1
                rw [Nat.sub_mul]; omega
              have spStep : Steps (app (denoteAtom w0 n a0) (denoteAtom w0 n a1))
                  (app (denoteAtom w0 n ⟨a0.k - dk, a0.d - dd, a0.base⟩)
                       (denoteAtom w0 n ⟨a1.k - dk, a1.d - dd, a1.base⟩)) := by
                simp only [denoteAtom]
                rw [heq0, heq1, wrapN_add 0 w0 (dk * n + dd), wrapN_add 0 w0 (dk * n + dd)]
                exact peel2_iter_noswap hw hpeel (dk * n + dd) _ _
                  (wrapN_closed hw ha0 _) (wrapN_closed hw ha1 _)
              exact HeadForce.of_steps (steps_applyArgs spStep (rest.map (denoteAtom w0 n)))
          | true =>
            simp only [↓reduceIte] at hstep
            split at hstep
            · rename_i h1
              simp only [Bool.and_eq_true, beq_iff_eq] at h1
              obtain ⟨rfl, rfl⟩ := h1
              simp only [Option.some.injEq, Prod.mk.injEq] at hstep
              obtain ⟨rfl, rfl⟩ := hstep
              refine ⟨fun a ha => ?_, ?_⟩
              · simp only [List.mem_cons] at ha
                rcases ha with rfl | rfl | hr
                · exact ha1
                · exact ha0
                · exact hrest a hr
              · simp only [Bool.false_eq_true, ↓reduceIte]
                have heq0 : a0.k * n + a0.d = (a0.k * n + (a0.d - 1)) + 1 := by omega
                have heq1 : a1.k * n + a1.d = (a1.k * n + (a1.d - 1)) + 1 := by omega
                have spStep : Steps (app (denoteAtom w0 n a0) (denoteAtom w0 n a1))
                    (app (denoteAtom w0 n ⟨a1.k, a1.d - 1, a1.base⟩)
                         (denoteAtom w0 n ⟨a0.k, a0.d - 1, a0.base⟩)) := by
                  simp only [denoteAtom]
                  rw [heq0, heq1]
                  exact peel2_step hw (swap := true) hpeel (wrapN_closed hw ha0 _) (wrapN_closed hw ha1 _)
                exact HeadForce.of_steps (steps_applyArgs spStep (rest.map (denoteAtom w0 n)))
            · split at hstep
              · rename_i heven
                simp only [Bool.and_eq_true, beq_iff_eq] at heven
                obtain ⟨hevk, hevd⟩ := heven
                simp only [Option.some.injEq, Prod.mk.injEq] at hstep
                obtain ⟨rfl, rfl⟩ := hstep
                refine ⟨fun a ha => ?_, ?_⟩
                · simp only [List.mem_cons] at ha
                  rcases ha with rfl | rfl | hr
                  · exact ha0
                  · exact ha1
                  · exact hrest a hr
                · simp only [Bool.false_eq_true, ↓reduceIte]
                  let m := (dk / 2) * n + dd / 2
                  have h2m : 2 * m = dk * n + dd := by
                    have hdk : 2 * (dk / 2) = dk := by omega
                    have hdd : 2 * (dd / 2) = dd := by omega
                    dsimp only [m]
                    rw [Nat.mul_add, ← Nat.mul_assoc, hdk, hdd]
                  have heq0 : a0.k * n + a0.d = 2 * m + ((a0.k - dk) * n + (a0.d - dd)) := by
                    have := Nat.mul_le_mul_right n hk0
                    rw [h2m, Nat.sub_mul]; omega
                  have heq1 : a1.k * n + a1.d = 2 * m + ((a1.k - dk) * n + (a1.d - dd)) := by
                    have := Nat.mul_le_mul_right n hk1
                    rw [h2m, Nat.sub_mul]; omega
                  have spStep : Steps (app (denoteAtom w0 n a0) (denoteAtom w0 n a1))
                      (app (denoteAtom w0 n ⟨a0.k - dk, a0.d - dd, a0.base⟩)
                           (denoteAtom w0 n ⟨a1.k - dk, a1.d - dd, a1.base⟩)) := by
                    simp only [denoteAtom]
                    rw [heq0, heq1, wrapN_add 0 w0 (2 * m), wrapN_add 0 w0 (2 * m)]
                    exact peel2_iter_even hw hpeel m _ _
                      (wrapN_closed hw ha0 _) (wrapN_closed hw ha1 _)
                  exact HeadForce.of_steps (steps_applyArgs spStep (rest.map (denoteAtom w0 n)))
              · cases hstep
        · cases hstep

def runOps (w0 : Term) (swap : Bool) : List Atom → Bool → List Op → Option (List Atom × Bool)
  | sp, strict, [] => some (sp, strict)
  | sp, strict, op :: ops =>
    match stepOp w0 swap sp op with
    | none => none
    | some (sp', st') => runOps w0 swap sp' (strict || st') ops

theorem runOps_sound {w0 : Term} {swap : Bool} {kPeel : Nat}
    (hw : closed 1 w0 = true)
    (hpeel : walkLo kPeel (app w0 (subst 0 (var 1) w0)) = some (peelTarget swap))
    (n : Nat) :
    ∀ ops sp st sp' st',
      (∀ a ∈ sp, closed 0 a.base = true) →
      runOps w0 swap sp st ops = some (sp', st') →
      if st' && !st then HeadStrict (denoteSpine w0 n sp) (denoteSpine w0 n sp')
      else HeadForce (denoteSpine w0 n sp) (denoteSpine w0 n sp')
  | [], sp, st, sp', st', _, h => by
    simp only [runOps, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    cases st <;> simp [HeadForce.refl]
  | op :: ops, sp, st, sp', st', hcl, h => by
    simp only [runOps] at h
    cases hs : stepOp w0 swap sp op with
    | none => rw [hs] at h; cases h
    | some pair =>
      rcases pair with ⟨sp1, st1⟩
      rw [hs] at h
      obtain ⟨hcl1, h1⟩ := stepOp_sound hw hpeel n hcl hs
      have h2 := runOps_sound hw hpeel n ops sp1 (st || st1) sp' st' hcl1 h
      cases st with
      | true =>
        simp only [Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte, Bool.true_or] at h2 ⊢
        cases st1 with
        | true => simp only [↓reduceIte] at h1; exact h1.toForce.trans h2
        | false => simp only [Bool.false_eq_true, ↓reduceIte] at h1; exact h1.trans h2
      | false =>
        simp only [Bool.not_false, Bool.and_true, Bool.false_or] at h2 ⊢
        cases st1 with
        | true =>
          simp only [↓reduceIte, Bool.not_true, Bool.and_false, Bool.false_eq_true] at h1 h2
          cases st' with
          | true => simp only [↓reduceIte]; exact h1.trans_force h2
          | false => simp only [Bool.false_eq_true, ↓reduceIte]; exact h1.toForce.trans h2
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false, Bool.and_true] at h1 h2
          cases st' with
          | true => simp only [↓reduceIte] at h2 ⊢; exact h1.trans_strict h2
          | false => simp only [Bool.false_eq_true, ↓reduceIte] at h2 ⊢; exact h1.trans h2

def shiftAtom (a : Atom) : Atom := ⟨a.k, a.d + a.k, a.base⟩

theorem denoteAtom_shift (w0 : Term) (n : Nat) (a : Atom) :
    denoteAtom w0 n (shiftAtom a) = denoteAtom w0 (n + 1) a := by
  simp only [denoteAtom, shiftAtom, Nat.mul_succ]
  congr 1; omega

theorem denoteSpine_shift (w0 : Term) (n : Nat) (sp : List Atom) :
    denoteSpine w0 n (sp.map shiftAtom) = denoteSpine w0 (n + 1) sp := by
  cases sp with
  | nil => rfl
  | cons a rest =>
    simp only [List.map_cons, denoteSpine, List.map_map, denoteAtom_shift]
    congr 1
    exact List.map_congr_left (fun x _ => denoteAtom_shift w0 n x)

def verify (t : Term) (c : Cert) : Bool :=
  if c.cut > 64 || c.kPeel > 32 || c.init.isEmpty || c.ops.length > 48 then false
  else if !(closed 1 c.w0 && c.init.all (fun a => closed 0 a.base)) then false
  else if walkLo c.kPeel (app c.w0 (subst 0 (var 1) c.w0)) != some (peelTarget c.swap) then false
  else match walkHead c.cut t with
  | none => false
  | some uEntry =>
    if !hasHeadPrefix (denoteSpine c.w0 0 c.init) uEntry then false
    else match runOps c.w0 c.swap c.init false c.ops with
    | some (spEnd, true) => spEnd == c.init.map shiftAtom
    | _ => false

theorem verify_sound {t : Term} {c : Cert} (h : verify t c = true) : ¬ HasNormalForm t := by
  unfold verify at h
  split at h; · cases h
  split at h; · cases h
  rename_i hcl_neg
  have hcl : (closed 1 c.w0 && c.init.all (fun a => closed 0 a.base)) = true := by
    cases hc : (closed 1 c.w0 && c.init.all (fun a => closed 0 a.base)) with
    | true => rfl | false => simp [hc] at hcl_neg
  simp only [Bool.and_eq_true, List.all_eq_true] at hcl
  obtain ⟨hw0, hinitCl⟩ := hcl
  split at h; · cases h
  rename_i hpeel_neg
  have hpeel : walkLo c.kPeel (app c.w0 (subst 0 (var 1) c.w0)) = some (peelTarget c.swap) := by
    cases hp : walkLo c.kPeel (app c.w0 (subst 0 (var 1) c.w0)) with
    | none => simp [hp] at hpeel_neg
    | some p =>
      by_cases heq : p = peelTarget c.swap
      · subst heq; rfl
      · simp [hp, heq] at hpeel_neg
  cases hcut : walkHead c.cut t with
  | none => simp only [hcut] at h; cases h
  | some uEntry =>
    simp only [hcut] at h
    split at h; · cases h
    rename_i hentry_neg
    have hentry : hasHeadPrefix (denoteSpine c.w0 0 c.init) uEntry = true := by
      cases he : hasHeadPrefix (denoteSpine c.w0 0 c.init) uEntry with
      | true => rfl | false => simp [he] at hentry_neg
    cases hrun : runOps c.w0 c.swap c.init false c.ops with
    | none => simp only [hrun] at h; cases h
    | some pair =>
      rcases pair with ⟨spEnd, stEnd⟩
      cases stEnd with
      | false => simp only [hrun] at h; cases h
      | true =>
        simp only [hrun, beq_iff_eq] at h
        have hchain : NoStops (denoteSpine c.w0 0 c.init) :=
          HeadStrict.noStops_chain (fun n => denoteSpine c.w0 n c.init)
            (fun n => by
              refine ⟨n + 1, ?_⟩
              have hs := runOps_sound hw0 hpeel n c.ops c.init false spEnd true hinitCl hrun
              simp only [Bool.not_false, Bool.and_true, ↓reduceIte] at hs
              rw [h, denoteSpine_shift] at hs
              exact hs)
            0
        exact ((HeadForce.of_steps (walkHead_steps hcut)).trans (hasHeadPrefix_force hentry)
          |>.noStops hchain).noNormalForm

end S2

-- ============================================================================
-- Section 2: Wire Parsers, Dispatcher, and Soundness Theorems (`BCL`)
-- ============================================================================

def parseS2Atom (s : String) : Option S2.Atom :=
  match s.splitOn "," with
  | [kS, dS, bS] => do
    let k ← kS.toNat?
    let d ← dS.toNat?
    let b ← parseBlc bS
    return ⟨k, d, b⟩
  | _ => none

def parseS2Out (s : String) : Option S2.OutSpec :=
  if s.startsWith "C=" then
    (parseBlc (s.drop 2).toString).map .const
  else if s.startsWith "A=" then
    match (s.drop 2).toString.splitOn "+" with
    | [iS, dS] => do return .arg (← iS.toNat?) (← dS.toNat?)
    | _ => none
  else none

def parseS2Op (s : String) : Option S2.Op :=
  match s.splitOn ":" with
  | ["H", aS, kS, outsS] => do
    let outs ← (outsS.splitOn "|").mapM parseS2Out
    return .headRule (← aS.toNat?) (← kS.toNat?) outs
  | ["W", aS, kS, outsS] => do
    let outs ← (outsS.splitOn "|").mapM parseS2Out
    return .wrapRule (← aS.toNat?) (← kS.toNat?) outs
  | ["P", dkS, ddS] => do
    return .peel (← dkS.toNat?) (← ddS.toNat?)
  | _ => none

inductive CounterLoopCert where
  | s1 (c : S1.Cert)
  | s2 (c : S2.Cert)

def parseCounterLoopCert (mode : String) (params : List String) : Option CounterLoopCert :=
  match mode, params with
  | "S1", [nlS, cutHS, cutBS, n0S, kUnfHS, kUnfLS, kPeelS, kFinS,
           w0S, baseS, y0S, state0S, peel0S, tailS, yNextS] => do
    let nl ← nlS.toNat?
    let cutH ← cutHS.toNat?
    let cutB ← cutBS.toNat?
    let n0 ← n0S.toNat?
    let kUnfH ← kUnfHS.toNat?
    let kUnfL ← kUnfLS.toNat?
    let kPeel ← kPeelS.toNat?
    let kFin ← kFinS.toNat?
    let w0 ← parseOpenBlc (nl + 1) w0S
    let base ← parseOpenBlc nl baseS
    let y0 ← parseOpenBlc nl y0S
    let state0 ← parseOpenBlc (nl + 2) state0S
    let peel0 ← parseOpenBlc (nl + 3) peel0S
    let tail ← parseOpenBlcList (nl + 2) tailS
    let yNext ← parseOpenBlc (nl + 2) yNextS
    return .s1 { nl, cutH, cutB, n0, kUnfH, kUnfL, kPeel, kFin,
                 w0, base, y0, state0, peel0, tail, yNext }
  | "S2", [cutS, swapS, kPeelS, w0S, initS, opsS] => do
    let cut ← cutS.toNat?
    let swap ← if swapS == "0" then some false else if swapS == "1" then some true else none
    let kPeel ← kPeelS.toNat?
    let w0 ← parseOpenBlc 1 w0S
    let init ← (initS.splitOn ";").mapM parseS2Atom
    let ops ← (opsS.splitOn ";").mapM parseS2Op
    return .s2 { cut, swap, kPeel, w0, init, ops }
  | _, _ => none

def verifyCounterLoopCert (t : Term) : CounterLoopCert → Bool
  | .s1 c => S1.verify t c
  | .s2 c => S2.verify t c

theorem verifyCounterLoopCert_sound {t : Term} {cert : CounterLoopCert}
    (h : verifyCounterLoopCert t cert = true) : ¬ HasNormalForm t := by
  cases cert with
  | s1 _ => exact S1.verify_sound h
  | s2 _ => exact S2.verify_sound h

def verifyCounterLoopTerm (mode : String) (t : Term) (params : List String) : Bool :=
  match parseCounterLoopCert mode params with
  | none => false
  | some cert => verifyCounterLoopCert t cert

theorem verifyCounterLoopTerm_sound {mode : String} {t : Term} {params : List String}
    (h : verifyCounterLoopTerm mode t params = true) : ¬ HasNormalForm t := by
  unfold verifyCounterLoopTerm at h
  cases hp : parseCounterLoopCert mode params with
  | none => simp [hp] at h
  | some cert => simp [hp] at h; exact verifyCounterLoopCert_sound h

def verifyBlcCounterLoop (bits : String) (cert : CounterLoopCert) : Bool :=
  match parseBlc bits with
  | none => false
  | some t => verifyCounterLoopCert t cert

theorem verifyBlcCounterLoop_sound {bits : String} {cert : CounterLoopCert} {t : Term}
    (hp : parseBlc bits = some t)
    (hv : verifyBlcCounterLoop bits cert = true) : ¬ HasNormalForm t := by
  unfold verifyBlcCounterLoop at hv
  rw [hp] at hv
  exact verifyCounterLoopCert_sound hv

def verifyBlcCounterLoopLine (args : List String) : Bool :=
  match args with
  | "BCL" :: mode :: bits :: params =>
    match parseBlc bits with
    | none => false
    | some t => verifyCounterLoopTerm mode t params
  | _ => false

theorem verifyBlcCounterLoopLine_sound {args : List String}
    (h : verifyBlcCounterLoopLine args = true) :
    ∃ mode bits params t,
      args = "BCL" :: mode :: bits :: params ∧
      parseBlc bits = some t ∧ ¬ HasNormalForm t := by
  unfold verifyBlcCounterLoopLine at h
  split at h
  · rename_i mode bits params
    cases hp : parseBlc bits with
    | none => simp [hp] at h
    | some t =>
      simp [hp] at h
      exact ⟨mode, bits, params, t, rfl, hp, verifyCounterLoopTerm_sound h⟩
  · cases h

-- Live `#guard` verifications on 14 real open targets across 1B (2), BLC 45 (4), and BLC 46 (9)!
-- Mode `S1` (10 targets):
#guard verifyBlcCounterLoopLine ["BCL", "S1", "010001101000010101100000101000000101101101110", "0", "0", "1", "0", "1", "0", "4", "5", "00000101101101110", "00010101100000101000000101101101110", "0010", "010001010110000010100000010110110111010", "01011000001010", "00000101101101110", "110"] == true -- LID 699505641 (1B)
#guard verifyBlcCounterLoopLine ["BCL", "S1", "010001101000011001011000110000101100010001110", "0", "0", "5", "0", "1", "5", "4", "2", "000101100010001110", "00011001011000110000101100010001110", "0010", "0100011001011000110000101100010001110000101100010001110", "011000110", "0001011000100000010110001000111110", "110"] == true -- LID 905624505 (1B) / B45_26
#guard verifyBlcCounterLoopLine ["BCL", "S1", "010001100011000010101101000110000101100010110", "0", "0", "3", "0", "1", "0", "4", "2", "000101100010110", "000000010101101000110000101100010110", "0010", "010001010110100011000010110001011010", "011010", "00110;000101100010110", "110"] == true -- B45_05
#guard verifyBlcCounterLoopLine ["BCL", "S1", "010001100011000010110100001100001111001100010", "0", "0", "3", "0", "1", "2", "6", "2", "0001100001111001100010", "0000010110100001100001111001100010", "0010", "01000101101000011000011110011000100001100001111001100010", "01000111001100010000111001100010", "000110000100011000011111100110001001100010", "110"] == true -- B45_07
#guard verifyBlcCounterLoopLine ["BCL", "S1", "010001100011000010110100001100101100010001110", "0", "0", "3", "0", "1", "12", "11", "1", "0001100101100010001110", "0000010110100001100101100010001110", "0010", "01000101101000011001011000100011100001100101100010001110", "0110010110001000110", "000110010110001000000110010110001000111110", "110"] == true -- B45_08
#guard verifyBlcCounterLoopLine ["BCL", "S1", "0100010110001101000000101011010001110000110110", "0", "0", "7", "1", "1", "1", "2", "5", "000110110", "00000101011010001110000110110", "0000000101011010001110000110110", "010100000101011010001110000110110000110001111010", "011010", "0000011000111110;000110110", "0001100011110"] == true -- B46_03
#guard verifyBlcCounterLoopLine ["BCL", "S1", "0100010110101000000101110100001011000110001110", "0", "0", "5", "1", "1", "6", "4", "3", "0001011000110001110", "00000101110100001011000110001110", "00000101110100001011000110001110", "010100000101110100001011000110001110000101100011000111100001011000110001110", "011000110", "001110;000101100011000000101100011000111110", "001110"] == true -- B46_10
#guard verifyBlcCounterLoopLine ["BCL", "S1", "0100010110101000000111001011010000101100010110", "1", "4", "0", "1", "1", "3", "4", "0", "0001011000101110", "00000111001011010000101100010110", "01011010000101100010110", "01010100000111001011010000101100010110000001110010110100001011000101101101110", "01110110", "0001011000101110;01011110111000010110001011110", "01011110111000010110001011110"] == true -- B46_12
#guard verifyBlcCounterLoopLine ["BCL", "S1", "0100011010000001011100000011001111101100111010", "1", "2", "0", "1", "1", "1", "4", "0", "000001100111110110", "000001011100000011001111101100111010", "0100000101110000001100111110110011101010", "01010000010111000000110011111011001110101101110", "010111000000110011111101100111011110", "-", "010000010111000000110011111011001110101110"] == true -- B46_29
#guard verifyBlcCounterLoopLine ["BCL", "S1", "0100011010000101100110001000010110000110111010", "0", "18", "19", "0", "1", "3", "2", "3", "000110110", "0010", "0010", "0101000101100110001000010110000110111010000110110000101100110001000010110000110111010", "011010", "000101100001100001101111010;000101100110001000010110000110111010", "110"] == true -- B46_47

-- Mode `S2` (4 targets: B46_04, B46_06, B46_62, B46_21 required subterm `F I F`):
#guard verifyBlcCounterLoopLine ["BCL", "S2", "010100000101011010110000110110001000000101011010110000110110", "0", "0", "2", "000110110", "0,0,00000101011010110000110110;1,0,0010;1,0,00000101011010110000110110", "H:2:2:A=1+0|A=1+0|A=0+0|A=1+1;P:1:0;H:2:2:A=1+0|A=1+0|A=0+0|A=1+1;P:1:0;H:1:1:A=0+0;H:1:1:A=0+0"] == true -- B46_21 (subterm F I F)
#guard verifyBlcCounterLoopLine ["BCL", "S2", "0100010110100000110000001010111010110000110110", "7", "0", "2", "000110110", "0,0,000001010111010110000110110;1,1,000001010111010110000110110;2,1,0000110", "H:2:2:A=0+0|A=1+0|A=0+0|A=1+1;P:1:1;H:2:2:A=0+0|A=1+0|A=0+0|A=1+1;P:1:0;H:2:2:A=0+0;P:0:1;H:2:2:A=0+0|A=1+0|A=0+0|A=1+1;P:1:1;H:2:2:A=0+0|A=1+0|A=0+0|A=1+1;P:1:1;H:2:2:A=0+0"] == true -- B46_06
#guard verifyBlcCounterLoopLine ["BCL", "S2", "0101000110100000010101110101100001101100000110", "7", "0", "2", "000110110", "0,0,000001010111010110000110110;1,1,000001010111010110000110110;2,1,0000110", "H:2:2:A=0+0|A=1+0|A=0+0|A=1+1;P:1:1;H:2:2:A=0+0|A=1+0|A=0+0|A=1+1;P:1:0;H:2:2:A=0+0;P:0:1;H:2:2:A=0+0|A=1+0|A=0+0|A=1+1;P:1:1;H:2:2:A=0+0|A=1+0|A=0+0|A=1+1;P:1:1;H:2:2:A=0+0"] == true -- B46_62
#guard verifyBlcCounterLoopLine ["BCL", "S2", "0100010110011010100000010110110000101100010110", "46", "1", "4", "000101100010110", "0,0,0000010110110000101100010110;0,2,0000010110110000101100010110;2,4,0000010110110000101100010110", "H:2:2:A=1+0|A=0+0|A=1+1;P:0:2;W:1:1:A=1+0|C=0010|A=0+0;H:2:2:A=1+0|A=0+0|A=1+1;W:1:1:A=1+0|C=0010|A=0+0;H:1:1:A=0+0;H:1:1:A=0+0;P:2:0;H:2:2:A=1+0|A=0+0|A=1+1;P:0:2;W:1:1:A=1+0|C=0010|A=0+0;H:2:2:A=1+0|A=0+0|A=1+1;W:1:1:A=1+0|C=0010|A=0+0;H:1:1:A=0+0;H:1:1:A=0+0;P:2:0;P:0:1;W:1:1:A=1+0|C=0010|A=0+0;H:2:2:A=1+0|A=0+0|A=1+1;W:1:1:A=1+0|C=0010|A=0+0;H:1:1:A=0+0;H:1:1:A=0+0"] == true -- B46_04

-- Negative `#guard`s on normalizing controls (`I`, `c2 c2`, `F F F`, `421127865`, `523469097`, `558284841`)
#guard verifyBlcCounterLoopLine ["BCL", "S1", "0010", "0", "0", "1", "0", "1", "0", "4", "5", "00000101101101110", "00010101100000101000000101101101110", "0010", "010001010110000010100000010110110111010", "01011000001010", "00000101101101110", "110"] == false -- I
#guard verifyBlcCounterLoopLine ["BCL", "S1", "0100000111001110100000011100111010", "0", "0", "1", "0", "1", "0", "4", "5", "00000101101101110", "00010101100000101000000101101101110", "0010", "010001010110000010100000010110110111010", "01011000001010", "00000101101101110", "110"] == false -- c2 c2
#guard verifyBlcCounterLoopLine ["BCL", "S1", "010001011010100010", "0", "0", "1", "0", "1", "0", "4", "5", "00000101101101110", "00010101100000101000000101101101110", "0010", "010001010110000010100000010110110111010", "01011000001010", "00000101101101110", "110"] == false -- F F F
#guard verifyBlcCounterLoopLine ["BCL", "S1", "01000110100001100110000001100001011110101110", "0", "0", "1", "0", "1", "0", "4", "5", "00000101101101110", "00010101100000101000000101101101110", "0010", "010001010110000010100000010110110111010", "01011000001010", "00000101101101110", "110"] == false -- LID 421127865
#guard verifyBlcCounterLoopLine ["BCL", "S1", "010001101000011000011100000011100111001111010", "0", "0", "5", "0", "1", "5", "4", "2", "000101100010001110", "00011001011000110000101100010001110", "0010", "0100011001011000110000101100010001110000101100010001110", "011000110", "0001011000100000010110001000111110", "110"] == false -- LID 523469097
#guard verifyBlcCounterLoopLine ["BCL", "S2", "010001101000011000011100111001100000011110001110", "7", "0", "2", "000110110", "0,0,000001010111010110000110110;1,1,000001010111010110000110110;2,1,0000110", "H:2:2:A=0+0|A=1+0|A=0+0|A=1+1;P:1:1;H:2:2:A=0+0|A=1+0|A=0+0|A=1+1;P:1:0;H:2:2:A=0+0;P:0:1;H:2:2:A=0+0|A=1+0|A=0+0|A=1+1;P:1:1;H:2:2:A=0+0|A=1+0|A=0+0|A=1+1;P:1:1;H:2:2:A=0+0"] == false -- LID 558284841

end Limb.Theory.CounterLoop
