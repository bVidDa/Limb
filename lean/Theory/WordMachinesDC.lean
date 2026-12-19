import Theory.WordMachinesDCProbe

/-!
Mode `DC` — DemandCycle (Note 49; BLC 44 Row 7 = LID 274586193).
Combines the explicit-stack eager spine (`WordMachinesDCBase`) and eta-free memoized CBN
demand prober (`WordMachinesDCProbe`) into `verifyDC` + `verifyDC_sound`.
Zero `sorry`, zero `axiom`, zero `partial`, standard Lean axioms only.
-/
namespace Limb.Theory.WordMachines
open Limb.Trap Limb.Trap.Term Limb.Height Limb.Verify

namespace DC

def checkDCAbstract (prefN startI endJ : Nat) : Bool :=
  match spineLoop 4000 320 [] (.step [] [.F, .F] [.F]) with
  | none => false
  | some path1 =>
    let w := concatPrefs path1
    if prefN + 3 > w.length then false
    else
      let pref := w.take prefN
      let seg := (w.drop prefN).take 3
      if !noQWord seg then false
      else match spineLoop 4000 320 [] (.step [] seg.reverse [.Q]) with
      | none => false
      | some path2 =>
        if !(startI < endJ && endJ < path2.length) then false
        else match path2[startI]?, path2[endJ]? with
        | some frI, some frJ =>
          if !frameEq frI frJ then false
          else
            let enterW := concatPrefs (path2.take startI)
            let loopW := concatPrefs ((path2.drop startI).take (endJ - startI))
            runProbeStrict loopW 50000 && runProbe enterW 50000 && runProbe pref 250000
        | _, _ => false

theorem list_take_succ_getElem {α : Type} (l : List α) (i : Nat) (hi : i < l.length) :
    l.take (i + 1) = l.take i ++ [l[i]] := by
  induction l generalizing i with
  | nil => cases hi
  | cons a rest ih =>
    cases i with
    | zero => rfl
    | succ i =>
      simp only [List.take_succ_cons, List.cons_append]
      exact congrArg (a :: ·) (ih i (Nat.lt_of_succ_lt_succ hi))

theorem list_split_last {α : Type} : ∀ (l : List α), l ≠ [] → ∃ init last, l = init ++ [last]
  | [], h => absurd rfl h
  | [x], _ => ⟨[], x, rfl⟩
  | a :: b :: rest, _ =>
    let ⟨init, last, heq⟩ := list_split_last (b :: rest) (by intro h; cases h)
    ⟨a :: init, last, by rw [heq]; rfl⟩

theorem checkDCAbstract_sound (L : Laws) (prefN startI endJ : Nat)
    (h : checkDCAbstract prefN startI endJ = true) : NoStops (app L.f (app L.f L.f)) := by
  unfold checkDCAbstract at h
  cases hp1 : spineLoop 4000 320 [] (.step [] [.F, .F] [.F]) with
  | none => rw [hp1] at h; cases h
  | some path1 =>
    rw [hp1] at h; dsimp only at h
    split at h; · cases h
    rename_i hlen1
    let w := concatPrefs path1
    let pref := w.take prefN
    let seg := (w.drop prefN).take 3
    let tail := (w.drop prefN).drop 3
    have hw_split : w = pref ++ seg ++ tail := by
      simp only [pref, seg, tail, List.append_assoc, List.take_append_drop]
    split at h; · cases h
    rename_i hnoQ_neg
    have hnoQ : noQWord seg = true := by
      cases hq : noQWord seg with | true => rfl | false => rw [hq] at hnoQ_neg; exact absurd rfl hnoQ_neg
    cases hp2 : spineLoop 4000 320 [] (.step [] seg.reverse [.Q]) with
    | none => rw [hp2] at h; cases h
    | some path2 =>
      rw [hp2] at h; dsimp only at h
      split at h; · cases h
      rename_i hidx_neg
      have hidx : startI < endJ ∧ endJ < path2.length := by
        cases h1 : decide (startI < endJ) with
        | false => simp [h1] at hidx_neg
        | true =>
          cases h2 : decide (endJ < path2.length) with
          | false => simp [h1, h2] at hidx_neg
          | true => exact ⟨of_decide_eq_true h1, of_decide_eq_true h2⟩
      have hi_lt : startI < path2.length := Nat.lt_trans hidx.1 hidx.2
      have hgetI : path2[startI]? = some path2[startI] := List.getElem?_eq_getElem hi_lt
      have hgetJ : path2[endJ]? = some path2[endJ] := List.getElem?_eq_getElem hidx.2
      rw [hgetI, hgetJ] at h; dsimp only at h
      split at h; · cases h
      rename_i hfeq_neg
      have hfeq : path2[startI] = path2[endJ] := frameEq_sound (by
        cases hq : frameEq path2[startI] path2[endJ] with
        | true => rfl | false => rw [hq] at hfeq_neg; exact absurd rfl hfeq_neg)
      simp only [Bool.and_eq_true] at h
      obtain ⟨⟨hloopB, henterB⟩, hprefB⟩ := h
      have hsp1 := spineLoop_sound L L.f (app L.f (app L.f L.f)) 4000 320 []
        (.step [] [.F, .F] [.F]) rfl
        (by simp [SStackWf, modeTerm, applyW, applyA, denoteVal, denoteA, denoteValAux]; exact .refl)
        path1 hp1
      have hpath1_ne : path1 ≠ [] := by
        intro hemp; subst hemp; simp [concatPrefs] at hlen1
      obtain ⟨init1, last1, hp1eq⟩ := list_split_last path1 hpath1_ne
      have hfff_w : Steps (app L.f (app L.f L.f)) (applyW L L.f w (frameBody L L.f last1)) := by
        cases hinit : init1 with
        | nil =>
          rw [hinit, List.nil_append] at hp1eq; rw [hp1eq] at hsp1
          have hweq : w = last1.pref := by simp [w, hp1eq, concatPrefs]
          rw [hweq]; exact hsp1.1
        | cons fr0 r0 =>
          rw [hinit] at hp1eq; rw [hp1eq] at hsp1
          have hcr := chain_reduce L L.f (fr0 :: r0) last1 hsp1.2
          have hs := hsp1.1.trans hcr
          have hweq : w = concatPrefs (fr0 :: r0) ++ last1.pref := by
            simp only [w, hp1eq, concatPrefs_append, concatPrefs, List.append_nil]
          rw [hweq, applyW_append]; exact hs
      let q1 := applyW L L.f tail (frameBody L L.f last1)
      have hsp2 := spineLoop_sound L q1 (applyW L q1 seg q1) 4000 320 []
        (.step [] seg.reverse [.Q]) rfl
        (by simp [SStackWf, modeTerm, denoteVal, denoteA, denoteValAux]; exact .refl)
        path2 hp2
      have hpath2_len : 0 < path2.length := by omega
      obtain ⟨fr2_0, rest2, hp2eq⟩ : ∃ a r, path2 = a :: r := by
        cases path2 with | nil => simp at hpath2_len | cons a r => exact ⟨a, r, rfl⟩
      rw [hp2eq] at hsp2
      have hchain2 : ChainOk L q1 path2 := by rw [hp2eq]; exact hsp2.2
      have hstart2 : Steps (applyW L q1 seg q1) (frameTerm L q1 fr2_0) := hsp2.1
      let enterW := concatPrefs (path2.take startI)
      have henter_steps : Steps (applyW L q1 seg q1) (applyW L q1 enterW (frameTerm L q1 path2[startI])) := by
        by_cases hsi : startI = 0
        · subst hsi
          simp only [enterW, List.take_zero, concatPrefs, applyW]
          have h0 : path2[0] = fr2_0 := by simp [hp2eq]
          rw [h0]; exact hstart2
        · have htk := chainOk_take L q1 (startI + 1) path2 hchain2
          rw [list_take_succ_getElem path2 startI hi_lt] at htk
          have hcr := chain_reduce L q1 (path2.take startI) path2[startI] htk
          have hhead : path2.take startI = fr2_0 :: rest2.take (startI - 1) := by
            obtain ⟨k, hk⟩ : ∃ k, startI = k + 1 := ⟨startI - 1, by omega⟩
            rw [hk, hp2eq]; simp
          rw [hhead] at hcr
          exact hstart2.trans (by simpa [enterW, hhead] using hcr)
      let loopPath := (path2.drop startI).take (endJ - startI)
      let loopW := concatPrefs loopPath
      have hloop_steps : Steps (frameTerm L q1 path2[startI])
          (applyW L q1 loopW (frameTerm L q1 path2[startI])) := by
        have hdrop := chainOk_drop L q1 startI path2 hchain2
        have hdlen : endJ - startI < (path2.drop startI).length := by simp; omega
        have htk := chainOk_take L q1 (endJ - startI + 1) (path2.drop startI) hdrop
        rw [list_take_succ_getElem (path2.drop startI) (endJ - startI) hdlen] at htk
        have hcr := chain_reduce L q1 loopPath ((path2.drop startI)[endJ - startI]) htk
        have hlp_ne : 0 < loopPath.length := by simp [loopPath]; omega
        obtain ⟨lp0, lpr, hlpeq⟩ : ∃ a r, loopPath = a :: r := by
          cases hlp : loopPath with | nil => simp [hlp] at hlp_ne | cons a r => exact ⟨a, r, rfl⟩
        have hlp0 : lp0 = path2[startI] := by
          have : loopPath[0] = path2[startI] := by simp [loopPath]
          rw [← this]; simp [hlpeq]
        have hlast : (path2.drop startI)[endJ - startI] = path2[endJ] := by
          simp [List.getElem_drop, Nat.add_sub_cancel' (Nat.le_of_lt hidx.1)]
        rw [hlpeq] at hcr; dsimp only at hcr
        rw [hlp0, hlast, ← hfeq] at hcr
        have hlw : concatPrefs (path2[startI] :: lpr) = loopW := by simp [loopW, hlpeq, hlp0]
        rw [hlw] at hcr; exact hcr
      have hloop_strict : HeadStrict (frameTerm L q1 path2[startI]) (frameTerm L q1 path2[startI]) :=
        (HeadForce.of_steps hloop_steps).trans_strict
          (runProbeStrict_sound L q1 (frameTerm L q1 path2[startI]) loopW 50000 hloopB)
      have hno_frI : NoStops (frameTerm L q1 path2[startI]) := hloop_strict.noStops_cycle
      have hno_seg : NoStops (applyW L q1 seg q1) :=
        ((HeadForce.of_steps henter_steps).trans
          (runProbe_sound L q1 (frameTerm L q1 path2[startI]) enterW 50000 henterB)).noStops hno_frI
      have hno_seg_f : NoStops (applyW L L.f seg q1) := by
        rw [applyW_noQ L L.f q1 seg hnoQ q1]; exact hno_seg
      have hno_w : NoStops (applyW L L.f w (frameBody L L.f last1)) := by
        rw [hw_split, applyW_append, applyW_append]
        exact (runProbe_sound L L.f (applyW L L.f seg q1) pref 250000 hprefB).noStops hno_seg_f
      exact (HeadForce.of_steps hfff_w).noStops hno_w

def verifyDC (t : Term) (cut outer inner prefN startI endJ : Nat) : Bool :=
  if outer == 0 || inner == 0 || cut > 32 || outer > 32 || inner > 32 then false
  else match walkHead cut t with
  | none => false
  | some u =>
    let p := splitApps u
    if !closed 0 p.1 then false
    else match p.2 with
    | app f1 f2 :: _ =>
      if f1 != p.1 || f2 != p.1 then false
      else match walkHead outer (app p.1 (var 0)) with
      | some (app (var 0) h0) =>
        if !closed 1 h0 then false
        else
          let lhs := app (app h0 (var 1)) (var 2)
          let rhs := app (var 0) (app (var 2) (app (var 2) (lam (var 2))))
          (walkHead inner lhs == some rhs) && checkDCAbstract prefN startI endJ
      | _ => false
    | _ => false

theorem verifyDC_sound {t : Term} {cut outer inner prefN startI endJ : Nat}
    (h : verifyDC t cut outer inner prefN startI endJ = true) : ¬ HasNormalForm t := by
  unfold verifyDC at h
  split at h; · cases h
  rename_i hnz
  have houter : 0 < outer := by cases outer with | zero => simp at hnz | succ _ => omega
  have hinner : 0 < inner := by cases inner with | zero => simp at hnz | succ _ => omega
  cases hcut : walkHead cut t with
  | none => rw [hcut] at h; cases h
  | some u =>
    rw [hcut] at h; dsimp only at h
    have hsp := splitApps_eq u
    generalize hs : splitApps u = sp at h hsp
    rcases sp with ⟨f, args⟩; dsimp only at h hsp
    split at h; · cases h
    rename_i hclf_neg
    have hclf : closed 0 f = true := by
      cases hc : closed 0 f with | true => rfl | false => rw [hc] at hclf_neg; exact absurd rfl hclf_neg
    cases args with
    | nil => cases h
    | cons a0 rest =>
      cases a0 with
      | var _ | lam _ => cases h
      | app f1 f2 =>
        dsimp only at h
        split at h; · cases h
        rename_i hff_eq
        simp only [Bool.or_eq_true, bne_iff_ne, not_or, Decidable.not_not] at hff_eq
        obtain ⟨hf1, hf2⟩ := hff_eq; rw [hf1, hf2] at hsp
        cases hF : walkHead outer (app f (var 0)) with
        | none => rw [hF] at h; cases h
        | some v =>
          rw [hF] at h
          cases v with
          | var _ | lam _ => cases h
          | app v1 h0 =>
            cases v1 with
            | lam _ | app _ _ => cases h
            | var i =>
              cases i with
              | succ _ => cases h
              | zero =>
                simp only [] at h
                split at h; · cases h
                rename_i hclh_neg
                have hclh : closed 1 h0 = true := by
                  cases hc : closed 1 h0 with
                  | true => rfl | false => rw [hc] at hclh_neg; exact absurd rfl hclh_neg
                simp only [Bool.and_eq_true, beq_iff_eq] at h
                have hlawF : ∀ x, HeadPlus (app f x) (app x (subst 0 x h0)) := fun x => by
                  have s := headPlus_subst (walkHead_plus houter hF) 0 x
                  simp only [subst, Nat.lt_irrefl, ite_false, ite_true,
                    closed_subst (Nat.le_refl 0) hclf] at s; exact s
                have hlawH : ∀ x y z, HeadPlus (app (app (subst 0 x h0) y) z)
                    (app x (app z (app z (KTerm y)))) := fun x y z => by
                  have s := headPlus_subst (headPlus_subst (headPlus_subst (walkHead_plus hinner h.1)
                    2 (lift0 2 z)) 1 (lift0 1 y)) 0 x
                  simp only [subst, Nat.lt_irrefl, ite_false, ite_true,
                    show 0 < 2 by omega, show 1 < 2 by omega, show 0 < 1 by omega,
                    show 2 < 3 by omega,
                    closed_subst (show 1 ≤ 2 by omega) hclh,
                    closed_subst (Nat.le_refl 1) hclh] at s
                  have hz : subst 0 x (subst 1 (lift0 1 y) (lift0 2 z)) = z := by
                    rw [subst_lift0 1 _ z, subst_lift0 0 _ z]; rfl
                  have hy : subst 0 x (lift0 1 y) = y := subst_lift0 0 _ y
                  have hky : subst 1 (lift 0 x) (lift 0 (lift0 1 y)) = lift 0 y := by
                    rw [← lift_sub_lo (lift0 1 y) x (Nat.zero_le 0), subst_lift0 0 _ y]; rfl
                  rw [hz, hy, hky] at s; exact s
                let L : Laws := ⟨f, h0, hclf, hclh, hlawF, hlawH⟩
                have hno := checkDCAbstract_sound L prefN startI endJ h.2
                have hforce : HeadForce t (app f (app f f)) :=
                  (HeadForce.of_steps (walkHead_steps hcut)).trans
                    (hsp ▸ HeadForce.applyArgs (app f (app f f)) rest)
                exact (hforce.noStops hno).noNormalForm

end DC

end Limb.Theory.WordMachines
