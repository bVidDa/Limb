import Theory.BohmLoopWeak

/-!
`BohmLoopMulti.lean` — 100% Pure-Beta (Zero Eta), 1-Way `MultiHolePairLoop(K)` Engine.

Generalizes `BohmLoopWeak.PairTerm` to an arbitrary multi-hole context `K : Term` (`var 0` hole):
  `MultiHolePairTerm K C1 C2 := subst 0 (\x. C1[ subst 0 (\y. C2[ x y ]) (liftAt 1 (d1+1) K) ]) K`
under `HasMultiHolePairLaw K`: `Plus K (C0[ var dw (\u. Ca[ var (dw+1+da) (\v. Cb[ u v ]) ]) ])`.

Wire mode: `BBL MPL <bits> <preIn> <preSteps> <subPath> <skipRo> <skipSteps> <lawIn> <lawSteps> <kBits>`.
Zero `sorry`, zero `axiom`, zero `partial`, zero `native_decide`, standard Lean axioms ONLY.
-/
namespace Limb.Theory.BohmLoopMulti
open Limb.Trap Limb.Trap.Term Limb.Verify
open Limb.Theory.LambdaI Limb.Theory.BohmLoopWeak

-- Section 1: De Bruijn `liftAt`/`subst` Lemmas & `MultiHolePairTerm` Self-Embedding
theorem lift_liftAt_le {c1 c2 n : Nat} (h1 : c1 ≤ c2) (h2 : c2 ≤ c1 + n) (t : Term) :
    lift c2 (liftAt c1 n t) = liftAt c1 (n + 1) t := by
  induction n generalizing c2 with
  | zero => have h : c2 = c1 := by omega
            subst h; rfl
  | succ n ih =>
    by_cases heq : c2 = c1
    · subst heq; rfl
    · cases c2 with | zero => omega | succ c2' => simp only [liftAt]; rw [← lift_lift _ (by omega), ih (by omega) (by omega)]; rfl

theorem liftAt_liftAt_le {c1 c2 n1 n2 : Nat} (h1 : c1 ≤ c2) (h2 : c2 ≤ c1 + n1) (t : Term) :
    liftAt c2 n2 (liftAt c1 n1 t) = liftAt c1 (n2 + n1) t := by
  induction n2 with
  | zero => simp [liftAt]
  | succ n2 ih => simp only [liftAt, ih]; rw [lift_liftAt_le h1 (by omega), show n2 + n1 + 1 = n2 + 1 + n1 by omega]

theorem liftAt_subst_hi {c n j : Nat} (h : j ≤ c) (u t : Term) :
    liftAt c n (subst j u t) = subst j (liftAt c n u) (liftAt (c + 1) n t) := by
  induction n with | zero => rfl | succ n ih => simp only [liftAt, ih, lift_sub_hi _ _ h]

theorem subst_liftAt_mem {c j n : Nat} (h1 : c ≤ j) (h2 : j < c + n) (u t : Term) :
    subst j u (liftAt c n t) = liftAt c (n - 1) t := by
  cases n with | zero => omega | succ n => rw [← lift_liftAt_le h1 (by omega), sub_lift]; rfl

theorem ctx_steps_fill (c : Ctx) {t1 t2 : Term} (h : Steps t1 t2) : Steps (c.fill t1) (c.fill t2) :=
  h.context c.fill (fun p => c.beta_fill p)

def MultiHolePairTerm (K : Term) (C1 C2 : Ctx) : Term :=
  subst 0 (lam (C1.fill (subst 0 (lam (C2.fill (app (var (C1.depth + 1 + C2.depth)) (var C2.depth))))
    (liftAt 1 (C1.depth + 1) K)))) K

def HasMultiHolePairLaw (K : Term) : Prop :=
  ∃ (C0 Ca Cb : Ctx), Plus K (C0.fill (app (var C0.depth) (lam (Ca.fill (app (var (C0.depth + 1 + Ca.depth))
    (lam (Cb.fill (app (var (Ca.depth + 1 + Cb.depth)) (var Cb.depth)))))))))

theorem HasMultiHolePairLaw.liftAt1_pres {K : Term} (hK : HasMultiHolePairLaw K) (n : Nat) :
    HasMultiHolePairLaw (liftAt 1 n K) := by
  obtain ⟨C0, Ca, Cb, hp⟩ := hK
  have hp' := plus_liftAt hp 1 n
  rw [C0.liftAt_fill 1 n, liftAt_app, liftAt_var_lt (by omega), liftAt_lam,
      Ca.liftAt_fill _ n, liftAt_app, liftAt_var_lt (by omega), liftAt_lam,
      Cb.liftAt_fill _ n, liftAt_app, liftAt_var_lt (by omega), liftAt_var_lt (by omega)] at hp'
  exact ⟨C0.liftCtx 1 n, Ca.liftCtx (1 + C0.depth + 1) n,
    Cb.liftCtx (1 + C0.depth + 1 + Ca.depth + 1) n, by simpa only [Ctx.depth_liftCtx] using hp'⟩

private theorem beta_a4_apply_multi (K : Term) (C1 C2 : Ctx) (m : Nat) (arg : Term) :
    let d1 := C1.depth; let d2 := C2.depth
    let a4 := lam (C1.fill (subst 0 (lam (C2.fill (app (var (d1 + 1 + d2)) (var d2)))) (liftAt 1 (d1 + 1) K)))
    ∃ (C1' C2' : Ctx), C1'.depth = d1 ∧ C2'.depth = d2 ∧
      Beta (app (liftN m a4) arg) (C1'.fill (subst 0
        (lam (C2'.fill (app (liftN (d1 + 1 + d2) arg) (var d2)))) (liftAt 1 (m + d1) K))) := by
  intro d1 d2 a4
  have hl : liftN m a4 = lam ((C1.liftCtx 1 m).fill (subst 0
      (lam ((C2.liftCtx (1 + d1 + 1) m).fill (app (var (d1 + 1 + d2)) (var d2)))) (liftAt 1 (m + (d1 + 1)) K))) := by
    dsimp only [a4, liftN]; rw [liftAt_lam, C1.liftAt_fill 1 m, liftAt_subst_hi (Nat.zero_le _),
      liftAt_liftAt_le (by omega) (by omega), liftAt_lam, C2.liftAt_fill _ m, liftAt_app, liftAt_var_lt (by omega), liftAt_var_lt (by omega)]
  rw [hl]
  refine ⟨(C1.liftCtx 1 m).substCtx 0 arg, (C2.liftCtx (1 + d1 + 1) m).substCtx (d1 + 1) (liftN (d1 + 1) arg),
    by rw [Ctx.depth_substCtx, Ctx.depth_liftCtx], by rw [Ctx.depth_substCtx, Ctx.depth_liftCtx], ?_⟩
  have hroot : Beta (app (lam ((C1.liftCtx 1 m).fill (subst 0
      (lam ((C2.liftCtx (1 + d1 + 1) m).fill (app (var (d1 + 1 + d2)) (var d2)))) (liftAt 1 (m + (d1 + 1)) K)))) arg)
    (subst 0 arg ((C1.liftCtx 1 m).fill (subst 0
      (lam ((C2.liftCtx (1 + d1 + 1) m).fill (app (var (d1 + 1 + d2)) (var d2)))) (liftAt 1 (m + (d1 + 1)) K)))) := .root
  rw [Ctx.subst_fill, Ctx.depth_liftCtx, show 0 + d1 = d1 by omega, sub_sub _ _ _ (Nat.zero_le d1),
      subst_liftAt_mem (c := 1) (j := d1 + 1) (by omega) (by omega), show m + (d1 + 1) - 1 = m + d1 by omega] at hroot
  simp only [subst] at hroot
  rw [show lift 0 (liftN d1 arg) = liftN (d1 + 1) arg from rfl, Ctx.subst_fill, Ctx.depth_liftCtx, subst,
      show subst (d1 + 1 + d2) (liftN d2 (liftN (d1 + 1) arg)) (var (d1 + 1 + d2)) = liftN (d1 + 1 + d2) arg by
        simp only [subst, Nat.lt_irrefl, ite_false, ite_true, liftN, liftAt_add]; exact congrArg (fun k => liftAt 0 k arg) (by omega),
      show subst (d1 + 1 + d2) (liftN d2 (liftN (d1 + 1) arg)) (var d2) = var d2 by simp [subst, show d2 < d1 + 1 + d2 by omega]] at hroot
  exact hroot

theorem MultiHolePairTerm_step {K : Term} (hK : HasMultiHolePairLaw K) (C1 C2 : Ctx) :
    ∃ (K' : Term) (C1' C2' : Ctx) (r : Term),
      HasMultiHolePairLaw K' ∧ Plus (MultiHolePairTerm K C1 C2) r ∧ Subterm (MultiHolePairTerm K' C1' C2') r := by
  let d1 := C1.depth; let d2 := C2.depth
  let a4 := lam (C1.fill (subst 0 (lam (C2.fill (app (var (d1 + 1 + d2)) (var d2)))) (liftAt 1 (d1 + 1) K)))
  obtain ⟨C0, Ca, Cb, hpK⟩ := hK
  let dw := C0.depth; let da := Ca.depth; let db := Cb.depth
  have hp0 := hpK.subst_body 0 a4
  rw [C0.subst_fill, subst, show 0 + dw = dw by omega, show subst dw (liftN dw a4) (var dw) = liftN dw a4 by simp [subst],
      subst, show lift 0 (liftN dw a4) = liftN (dw + 1) a4 from rfl, Ca.subst_fill, subst,
      show subst (dw + 1 + da) (liftN da (liftN (dw + 1) a4)) (var (dw + 1 + da)) = liftN (dw + 1 + da) a4 by
        simp only [subst, Nat.lt_irrefl, ite_false, ite_true, liftN, liftAt_add]; exact congrArg (fun k => liftAt 0 k a4) (by omega),
      subst, show lift 0 (liftN da (liftN (dw + 1) a4)) = liftN (dw + 1 + da + 1) a4 by
        change liftAt 0 1 (liftAt 0 da (liftAt 0 (dw + 1) a4)) = liftAt 0 (dw + 1 + da + 1) a4
        rw [liftAt_add, liftAt_add]; exact congrArg (fun k => liftAt 0 k a4) (by omega),
      Cb.subst_fill, subst,
      show subst (dw + 1 + da + 1 + db) (liftN db (liftN (dw + 1 + da + 1) a4)) (var (da + 1 + db)) = var (da + 1 + db) by simp [subst, show da + 1 + db < dw + 1 + da + 1 + db by omega],
      show subst (dw + 1 + da + 1 + db) (liftN db (liftN (dw + 1 + da + 1) a4)) (var db) = var db by simp [subst, show db < dw + 1 + da + 1 + db by omega]] at hp0
  let C0' := C0.substCtx 0 a4; let Ca' := Ca.substCtx (dw + 1) (liftN (dw + 1) a4)
  let Cb' := Cb.substCtx (dw + 1 + da + 1) (liftN (dw + 1 + da + 1) a4)
  let B6 := Cb'.fill (app (var (da + 1 + db)) (var db)); let B5 := Ca'.fill (app (liftN (dw + 1 + da) a4) (lam B6))
  have hda' : Ca'.depth = da := Ca.depth_substCtx _ _; have hdb' : Cb'.depth = db := Cb.depth_substCtx _ _
  obtain ⟨C1_1, C2_1, hd1_1, hd2_1, hb1⟩ := beta_a4_apply_multi K C1 C2 dw (lam B5)
  have hp1 : Plus (MultiHolePairTerm K C1 C2) (C0'.fill (C1_1.fill (subst 0
      (lam (C2_1.fill (app (liftN (d1 + 1 + d2) (lam B5)) (var d2)))) (liftAt 1 (dw + d1) K)))) := hp0.trans (.single (C0'.beta_fill hb1))
  let n12 := d1 + 1 + d2; let Ca_2 := (Ca'.liftCtx 1 n12).substCtx 0 (var d2)
  let Cb_2 := (Cb'.liftCtx (1 + da + 1) n12).substCtx (da + 1) (var (d2 + da + 1))
  have hda2 : Ca_2.depth = da := by rw [Ctx.depth_substCtx, Ctx.depth_liftCtx, hda']
  have hdb2 : Cb_2.depth = db := by rw [Ctx.depth_substCtx, Ctx.depth_liftCtx, hdb']
  let m := d1 + d2 + dw + 1 + da; let B6' := Cb_2.fill (app (var (d2 + da + 1 + db)) (var db))
  have hb2 : Beta (app (liftN n12 (lam B5)) (var d2)) (Ca_2.fill (app (liftN m a4) (lam B6'))) := by
    have hlB5 : liftN n12 (lam B5) = lam ((Ca'.liftCtx 1 n12).fill (app (liftN (n12 + (dw + 1 + da)) a4)
        (lam ((Cb'.liftCtx (1 + da + 1) n12).fill (app (var (da + 1 + db)) (var db)))))) := by
      dsimp only [B5, B6, liftN]; rw [liftAt_lam, Ca'.liftAt_fill 1 n12, hda', liftAt_app,
        liftAt_liftN_le (by omega), liftAt_lam, Cb'.liftAt_fill _ n12, hdb', liftAt_app, liftAt_var_lt (by omega), liftAt_var_lt (by omega)]
    rw [hlB5]
    have hr : Beta (app (lam ((Ca'.liftCtx 1 n12).fill (app (liftN (n12 + (dw + 1 + da)) a4)
        (lam ((Cb'.liftCtx (1 + da + 1) n12).fill (app (var (da + 1 + db)) (var db))))))) (var d2))
      (subst 0 (var d2) ((Ca'.liftCtx 1 n12).fill (app (liftN (n12 + (dw + 1 + da)) a4)
        (lam ((Cb'.liftCtx (1 + da + 1) n12).fill (app (var (da + 1 + db)) (var db))))))) := .root
    rw [Ctx.subst_fill, Ctx.depth_liftCtx, hda', subst, show 0 + da = da by omega,
        subst_liftN_lt (by omega), show n12 + (dw + 1 + da) - 1 = m by omega] at hr
    simp only [subst] at hr
    have hlv : lift 0 (liftN da (var d2)) = var (d2 + da + 1) := by dsimp only [liftN]; rw [liftAt_var_ge (Nat.zero_le d2), lift]; simp [show ¬ (d2 + da < 0) by omega]
    rw [hlv, Ctx.subst_fill, Ctx.depth_liftCtx, hdb', subst,
        show subst (da + 1 + db) (liftN db (var (d2 + da + 1))) (var (da + 1 + db)) = var (d2 + da + 1 + db) by simp [subst, liftAt_var_ge (Nat.zero_le _)],
        show subst (da + 1 + db) (liftN db (var (d2 + da + 1))) (var db) = var db by simp [subst, show db < da + 1 + db by omega]] at hr
    exact hr
  obtain ⟨C1_2, C2_2, hd1_2, hd2_2, hb3⟩ := beta_a4_apply_multi K C1 C2 m (lam B6')
  let Cb_3 := (Cb_2.liftCtx 1 n12).substCtx 0 (var d2)
  have hdb3 : Cb_3.depth = db := by rw [Ctx.depth_substCtx, Ctx.depth_liftCtx, hdb2]
  have hb4 : Beta (app (liftN n12 (lam B6')) (var d2))
      (Cb_3.fill (app (var ((d2 + da + d1) + 1 + (d2 + db))) (var (d2 + db)))) := by
    have hlB6 : liftN n12 (lam B6') = lam ((Cb_2.liftCtx 1 n12).fill (app (var (d2 + da + 1 + db + n12)) (var db))) := by
      dsimp only [B6', liftN]; rw [liftAt_lam, Cb_2.liftAt_fill 1 n12, hdb2, liftAt_app, liftAt_var_ge (by omega), liftAt_var_lt (by omega)]
    rw [hlB6]
    have hr : Beta (app (lam ((Cb_2.liftCtx 1 n12).fill (app (var (d2 + da + 1 + db + n12)) (var db)))) (var d2))
      (subst 0 (var d2) ((Cb_2.liftCtx 1 n12).fill (app (var (d2 + da + 1 + db + n12)) (var db)))) := .root
    rw [Ctx.subst_fill, Ctx.depth_liftCtx, hdb2, subst, show 0 + db = db by omega,
        show subst db (liftN db (var d2)) (var (d2 + da + 1 + db + n12)) = var ((d2 + da + d1) + 1 + (d2 + db)) by
          simp only [subst, show ¬ (d2 + da + 1 + db + n12 < db) by omega, show d2 + da + 1 + db + n12 ≠ db by omega, ite_false]; exact congrArg var (by omega),
        show subst db (liftN db (var d2)) (var db) = var (d2 + db) by simp [subst, liftAt_var_ge (Nat.zero_le d2)]] at hr
    exact hr
  let K' := liftAt 1 (dw + d1) K
  let C1_new := C2_1.comp (Ca_2.comp C1_2); let C2_new := C2_2.comp Cb_3
  have hd1_new : C1_new.depth = d2 + da + d1 := by simp only [C1_new, Ctx.depth_comp, hd2_1, hda2, hd1_2]; omega
  have hd2_new : C2_new.depth = d2 + db := by simp only [C2_new, Ctx.depth_comp, hd2_2, hdb3]; rfl
  have hK'_eq : liftAt 1 (m + d1) K = liftAt 1 (C1_new.depth + 1) K' := by
    dsimp only [K']; rw [liftAt_add, hd1_new]; exact congrArg (fun k => liftAt 1 k K) (by omega)
  let t_old := lam (C2_1.fill (app (liftN n12 (lam B5)) (var d2)))
  let t_new := lam (C1_new.fill (subst 0 (lam (C2_new.fill (app (var (C1_new.depth + 1 + C2_new.depth)) (var C2_new.depth)))) (liftAt 1 (C1_new.depth + 1) K')))
  have hsteps_t : Steps t_old t_new := by
    have s2 : Steps t_old (lam (C2_1.fill (Ca_2.fill (app (liftN m a4) (lam B6'))))) := .next (.body (C2_1.beta_fill hb2)) .refl
    have s3 : Steps (lam (C2_1.fill (Ca_2.fill (app (liftN m a4) (lam B6')))))
        (lam (C2_1.fill (Ca_2.fill (C1_2.fill (subst 0 (lam (C2_2.fill (app (liftN n12 (lam B6')) (var d2)))) (liftAt 1 (m + d1) K)))))) :=
      .next (.body (C2_1.beta_fill (Ca_2.beta_fill hb3))) .refl
    have s4_in : Steps (lam (C2_2.fill (app (liftN n12 (lam B6')) (var d2))))
        (lam (C2_new.fill (app (var (C1_new.depth + 1 + C2_new.depth)) (var C2_new.depth)))) := by
      have raw : Beta _ (lam (C2_2.fill (Cb_3.fill (app (var ((d2 + da + d1) + 1 + (d2 + db))) (var (d2 + db)))))) := .body (C2_2.beta_fill hb4)
      have heq : lam (C2_2.fill (Cb_3.fill (app (var ((d2 + da + d1) + 1 + (d2 + db))) (var (d2 + db))))) =
          lam (C2_new.fill (app (var (C1_new.depth + 1 + C2_new.depth)) (var C2_new.depth))) := by rw [hd1_new, hd2_new]; dsimp only [C2_new]; rw [Ctx.fill_comp]
      rw [heq] at raw; exact .next raw .refl
    have hctx := (ctx_steps_fill C2_1 (ctx_steps_fill Ca_2 (ctx_steps_fill C1_2 (steps_subst_arg s4_in 0 (liftAt 1 (m + d1) K))))).context lam Beta.body
    have heq : lam (C2_1.fill (Ca_2.fill (C1_2.fill (subst 0 (lam (C2_new.fill (app (var (C1_new.depth + 1 + C2_new.depth)) (var C2_new.depth)))) (liftAt 1 (m + d1) K))))) = t_new := by
      rw [hK'_eq]; dsimp only [t_new, C1_new]; simp only [Ctx.fill_comp]
    exact (s2.trans s3).trans (heq ▸ hctx)
  exact ⟨K', C1_new, C2_new, C0'.fill (C1_1.fill (MultiHolePairTerm K' C1_new C2_new)),
    HasMultiHolePairLaw.liftAt1_pres ⟨C0, Ca, Cb, hpK⟩ (dw + d1),
    hp1.trans_steps (ctx_steps_fill C0' (ctx_steps_fill C1_1 (steps_subst_arg hsteps_t 0 K'))),
    (C1_1.subterm_fill _).trans (C0'.subterm_fill _)⟩

theorem MultiHolePairTerm_noSN {K : Term} (hK : HasMultiHolePairLaw K) (C1 C2 : Ctx) :
    ¬ SN (MultiHolePairTerm K C1 C2) := by
  let S := { x : Term × Ctx × Ctx // HasMultiHolePairLaw x.1 }
  refine SN.no_chain (fun s : S => MultiHolePairTerm s.1.1 s.1.2.1 s.1.2.2) ?_ ⟨⟨K, C1, C2⟩, hK⟩
  rintro ⟨⟨K0, C10, C20⟩, hK0⟩; obtain ⟨K', C1', C2', r, hK', hp, hsub⟩ := MultiHolePairTerm_step hK0 C10 C20
  exact ⟨⟨⟨K', C1', C2'⟩, hK'⟩, r, hp, hsub⟩

-- Section 2: `stepIn`, Open-BLC Parser, Subterm Path, & Multi-Hole Context-Skipper
def stepIn : Term → Option Term
  | var _ => none
  | lam b => (stepIn b).map lam
  | app f a => match stepIn f with
    | some f' => some (app f' a)
    | none => match stepIn a with
      | some a' => some (app f a')
      | none => match f with | lam b => some (subst 0 a b) | _ => none
theorem stepIn_beta {t u : Term} (h : stepIn t = some u) : Beta t u := by
  induction t generalizing u with
  | var _ => cases h
  | lam b ih => unfold stepIn at h; cases hb : stepIn b with | none => simp [hb] at h | some b' => simp [hb] at h; subst h; exact .body (ih hb)
  | app f a ihf iha =>
    unfold stepIn at h; cases hf : stepIn f with
    | some f' => rw [hf] at h; cases h; exact .left (ihf hf)
    | none => rw [hf] at h; cases ha : stepIn a with
      | some a' => rw [ha] at h; cases h; exact .right (iha ha)
      | none => rw [ha] at h; cases f with | lam b => cases h; exact .root | var _ | app _ _ => cases h

def reduceStrat (inOrder : Bool) : Nat → Term → Term × Bool
  | 0, t => (t, false)
  | n + 1, t => match (if inOrder then stepIn t else stepLo t) with | none => (t, false) | some t' => ((reduceStrat inOrder n t').1, true)
private theorem stepOrd_beta {inOrder : Bool} {t u : Term} (h : (if inOrder then stepIn t else stepLo t) = some u) : Beta t u := by
  cases inOrder with | true => exact stepIn_beta h | false => exact stepLo_beta h
theorem reduceStrat_steps (inOrder : Bool) (n : Nat) (t : Term) : Steps t (reduceStrat inOrder n t).1 := by
  induction n generalizing t with | zero => exact .refl | succ n ih =>
    unfold reduceStrat; cases hs : (if inOrder then stepIn t else stepLo t) with | none => exact .refl | some t' => exact .next (stepOrd_beta hs) (ih t')
theorem reduceStrat_plus {inOrder : Bool} {n : Nat} {t : Term} (h : (reduceStrat inOrder n t).2 = true) : Plus t (reduceStrat inOrder n t).1 := by
  cases n with | zero => cases h | succ n =>
    unfold reduceStrat at h ⊢; cases hs : (if inOrder then stepIn t else stepLo t) with
    | none => simp [hs] at h | some t' => exact (Plus.single (stepOrd_beta hs)).trans_steps (reduceStrat_steps inOrder n t')

def countOnesOpen : List Char → Nat → Option (Nat × List Char)
  | '0' :: rest, k => some (k, rest) | '1' :: rest, k => countOnesOpen rest (k + 1) | _, _ => none
def parseOpenBlcAux : Nat → List Char → Option (Term × List Char)
  | 0, _ => none
  | fuel + 1, '0' :: '0' :: cs => do let (b, r) ← parseOpenBlcAux fuel cs; return (lam b, r)
  | fuel + 1, '0' :: '1' :: cs => do let (f, m) ← parseOpenBlcAux fuel cs; let (a, r) ← parseOpenBlcAux fuel m; return (app f a, r)
  | _ + 1, '1' :: cs => do let (i, r) ← countOnesOpen cs 0; return (var i, r)
  | _, _ => none
def parseOpenBlc (bits : String) : Option Term := do
  let cs := bits.toList; let (t, rest) ← parseOpenBlcAux (cs.length + 1) cs; guard rest.isEmpty; return t

def followSubPath : List Char → Term → Option Term
  | [], t => some t | '0' :: cs, lam b => followSubPath cs b
  | '0' :: cs, app f _ => followSubPath cs f | '1' :: cs, app _ a => followSubPath cs a | _, _ => none
theorem followSubPath_subterm {cs : List Char} {t s : Term} (h : followSubPath cs t = some s) : Subterm s t := by
  induction cs generalizing t with
  | nil => cases h; exact .here
  | cons c rest ih =>
    cases t with
    | var _ => by_cases h0 : c = '0' <;> by_cases h1 : c = '1' <;> simp [followSubPath, h0, h1] at h
    | lam b => by_cases hc : c = '0' <;> simp [followSubPath, hc] at h; exact .body (ih h)
    | app f a =>
      by_cases h0 : c = '0'
      · simp [followSubPath, h0] at h; exact .left (ih h)
      · by_cases h1 : c = '1' <;> simp [followSubPath, h0, h1] at h; exact .right (ih h)

def matchCtx1Aux (amb : Nat) : Nat → Term → Term → Option (Option Term)
  | dp, var j, t =>
    if j == dp then (unlift dp 0 t).map some
    else if j < dp then if t == var j then some none else none
    else if t == var (j - 1 + amb) then some none else none
  | dp, lam pb, lam tb => matchCtx1Aux amb (dp + 1) pb tb
  | dp, app pf pa, app tf ta => do
    let b1 ← matchCtx1Aux amb dp pf tf; let b2 ← matchCtx1Aux amb dp pa ta
    match b1, b2 with | none, b => some b | b, none => some b | some a1, some a2 => if a1 == a2 then some (some a1) else none
  | _, _, _ => none
def matchCtx1 (K : Term) (amb : Nat) (t : Term) : Option Term :=
  if let var _ := K then none
  else match matchCtx1Aux amb 0 K t with | some (some arg) => if subst 0 arg (liftAt 1 amb K) == t then some arg else none | _ => none
theorem matchCtx1_sound {K : Term} {amb : Nat} {t arg : Term} (h : matchCtx1 K amb t = some arg) : t = subst 0 arg (liftAt 1 amb K) := by
  unfold matchCtx1 at h; split at h
  · cases h
  · split at h
    · split at h
      · cases h; exact (beq_iff_eq.mp ‹_›).symm
      · cases h
    · cases h

def termSize : Term → Nat
  | var _ => 1 | lam b => termSize b + 1 | app f a => termSize f + termSize a + 1
def stepSkipCtxFuel (K : Term) (ro : Bool) : Nat → Nat → Term → Option Term
  | 0, _, _ => none
  | fuel + 1, d, t => match matchCtx1 K d t with
    | some arg => (stepSkipCtxFuel K ro fuel d arg).map (subst 0 · (liftAt 1 d K))
    | none => match t with
      | var _ => none | lam b => (stepSkipCtxFuel K ro fuel (d + 1) b).map lam
      | app f a =>
        if ro then match stepSkipCtxFuel K ro fuel d a with
          | some a' => some (app f a')
          | none => match f with | lam b => some (subst 0 a b) | _ => (stepSkipCtxFuel K ro fuel d f).map (app · a)
        else match f with
          | lam b => some (subst 0 a b)
          | _ => match stepSkipCtxFuel K ro fuel d f with
            | some f' => some (app f' a) | none => (stepSkipCtxFuel K ro fuel d a).map (app f)
theorem stepSkipCtxFuel_steps {K : Term} {ro : Bool} {fuel d : Nat} {t u : Term} (h : stepSkipCtxFuel K ro fuel d t = some u) : Steps t u := by
  induction fuel generalizing d t u with
  | zero => cases h
  | succ fuel ih =>
    unfold stepSkipCtxFuel at h; cases hm : matchCtx1 K d t with
    | some arg => rw [hm] at h; cases hs : stepSkipCtxFuel K ro fuel d arg with
      | none => simp [hs] at h | some arg' => simp [hs] at h; subst h; rw [matchCtx1_sound hm]; exact steps_subst_arg (ih hs) 0 (liftAt 1 d K)
    | none => rw [hm] at h; cases t with
      | var _ => cases h
      | lam b => cases hb : stepSkipCtxFuel K ro fuel (d + 1) b with | none => simp [hb] at h | some b' => simp [hb] at h; subst h; exact (ih hb).context lam Beta.body
      | app f a => cases ro with
        | true =>
          simp only [↓reduceIte] at h; cases ha : stepSkipCtxFuel K true fuel d a with
          | some a' => simp [ha] at h; subst h; exact (ih ha).context (app f) Beta.right
          | none => simp only [ha] at h; cases f with
            | lam b => simp at h; subst h; exact .next .root .refl
            | var i => cases hf : stepSkipCtxFuel K true fuel d (var i) with | none => simp [hf] at h | some f' => simp [hf] at h; subst h; exact (ih hf).context (app · a) Beta.left
            | app f1 f2 => cases hf : stepSkipCtxFuel K true fuel d (app f1 f2) with | none => simp [hf] at h | some f' => simp [hf] at h; subst h; exact (ih hf).context (app · a) Beta.left
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at h; cases f with
          | lam b => simp at h; subst h; exact .next .root .refl
          | var i => cases hf : stepSkipCtxFuel K false fuel d (var i) with
            | some f' => simp [hf] at h; subst h; exact (ih hf).context (app · a) Beta.left
            | none => simp only [hf] at h; cases ha : stepSkipCtxFuel K false fuel d a with | none => simp [ha] at h | some a' => simp [ha] at h; subst h; exact (ih ha).context (app (var i)) Beta.right
          | app f1 f2 => cases hf : stepSkipCtxFuel K false fuel d (app f1 f2) with
            | some f' => simp [hf] at h; subst h; exact (ih hf).context (app · a) Beta.left
            | none => simp only [hf] at h; cases ha : stepSkipCtxFuel K false fuel d a with | none => simp [ha] at h | some a' => simp [ha] at h; subst h; exact (ih ha).context (app (app f1 f2)) Beta.right

def reduceSkipCtx (K : Term) (ro : Bool) : Nat → Term → Term
  | 0, t => t | n + 1, t => match stepSkipCtxFuel K ro (termSize t + 1) 0 t with | none => t | some t' => reduceSkipCtx K ro n t'
theorem reduceSkipCtx_steps (K : Term) (ro : Bool) (n : Nat) (t : Term) : Steps t (reduceSkipCtx K ro n t) := by
  induction n generalizing t with | zero => exact .refl | succ n ih =>
    unfold reduceSkipCtx; cases hs : stepSkipCtxFuel K ro (termSize t + 1) 0 t with | none => exact .refl | some t' => exact (stepSkipCtxFuel_steps hs).trans (ih t')

-- Section 3: `findMultiPairSub` & `verifyMultiHolePairLoop` + Soundness
def hitMultiInner (K : Term) (dd d1 : Nat) (t : Term) : Option (Ctx × Ctx) :=
  match matchCtx1 K (dd + 1 + d1) t with | some (lam by_) => (findAppVars (d1 + 1) 0 0 by_).map fun c2 => (.hole, c2) | _ => none
theorem hitMultiInner_sound {K : Term} {dd d1 : Nat} {t : Term} {c1 c2 : Ctx} (h : hitMultiInner K dd d1 t = some (c1, c2)) :
    t = c1.fill (subst 0 (lam (c2.fill (app (var (d1 + c1.depth + 1 + c2.depth)) (var c2.depth)))) (liftAt 1 (dd + 1 + (d1 + c1.depth)) K)) := by
  unfold hitMultiInner at h; cases hm : matchCtx1 K (dd + 1 + d1) t with
  | none => simp [hm] at h
  | some arg => simp only [hm] at h; cases arg with
    | var _ | app _ _ => cases h
    | lam by_ => cases hfa : findAppVars (d1 + 1) 0 0 by_ with
      | none => simp [hfa] at h | some c2' =>
        simp [hfa] at h; rcases h with ⟨rfl, rfl⟩; have hb := findAppVars_sound hfa
        simp only [Nat.add_zero, Nat.zero_add] at hb; simp only [Ctx.fill, Ctx.depth, Nat.add_zero]; rw [← hb]; exact matchCtx1_sound hm

def findMultiInnerPair (K : Term) (dd : Nat) : Nat → Term → Option (Ctx × Ctx)
  | d1, t => match hitMultiInner K dd d1 t with
    | some r => some r
    | none => match t with
      | var _ => none | lam b => (findMultiInnerPair K dd (d1 + 1) b).map fun (c1, c2) => (.lam c1, c2)
      | app f a => match findMultiInnerPair K dd d1 f with
        | some (c1, c2) => some (.appR c1 a, c2) | none => (findMultiInnerPair K dd d1 a).map fun (c1, c2) => (.appL f c1, c2)
theorem findMultiInnerPair_sound {K : Term} {dd d1 : Nat} {t : Term} {c1 c2 : Ctx} (h : findMultiInnerPair K dd d1 t = some (c1, c2)) :
    t = c1.fill (subst 0 (lam (c2.fill (app (var (d1 + c1.depth + 1 + c2.depth)) (var c2.depth)))) (liftAt 1 (dd + 1 + (d1 + c1.depth)) K)) := by
  induction t generalizing d1 c1 c2 with
  | var i => unfold findMultiInnerPair at h; cases hh : hitMultiInner K dd d1 (var i) with | some r => simp [hh] at h; subst h; exact hitMultiInner_sound hh | none => simp [hh] at h
  | lam b ih => unfold findMultiInnerPair at h; cases hh : hitMultiInner K dd d1 (lam b) with
    | some r => simp [hh] at h; subst h; exact hitMultiInner_sound hh
    | none => simp only [hh] at h; cases hb : findMultiInnerPair K dd (d1 + 1) b with
      | none => simp [hb] at h | some p =>
        rcases p with ⟨c1', c2'⟩; simp [hb] at h; rcases h with ⟨rfl, rfl⟩
        have := ih hb; simp only [Ctx.fill, Ctx.depth]; rw [show d1 + (c1'.depth + 1) = d1 + 1 + c1'.depth by omega]; exact congrArg lam this
  | app f a ihf iha => unfold findMultiInnerPair at h; cases hh : hitMultiInner K dd d1 (app f a) with
    | some r => simp [hh] at h; subst h; exact hitMultiInner_sound hh
    | none => simp only [hh] at h; cases hf : findMultiInnerPair K dd d1 f with
      | some p => rcases p with ⟨c1', c2'⟩; simp [hf] at h; rcases h with ⟨rfl, rfl⟩; exact congrArg (app · a) (ihf hf)
      | none => simp only [hf] at h; cases ha : findMultiInnerPair K dd d1 a with
        | none => simp [ha] at h | some p => rcases p with ⟨c1', c2'⟩; simp [ha] at h; rcases h with ⟨rfl, rfl⟩; exact congrArg (app f) (iha ha)

def hitMultiOuter (K : Term) (d : Nat) (t : Term) : Option (Nat × Ctx × Ctx) :=
  match matchCtx1 K d t with | some (lam bx) => (findMultiInnerPair K d 0 bx).map fun (c1, c2) => (d, c1, c2) | _ => none
theorem hitMultiOuter_sound {K : Term} {d dd : Nat} {t : Term} {c1 c2 : Ctx} (h : hitMultiOuter K d t = some (dd, c1, c2)) :
    Subterm (MultiHolePairTerm (liftAt 1 dd K) c1 c2) t := by
  unfold hitMultiOuter at h; cases hm : matchCtx1 K d t with
  | none => simp [hm] at h
  | some arg => simp only [hm] at h; cases arg with
    | var _ | app _ _ => cases h
    | lam bx => cases hin : findMultiInnerPair K d 0 bx with
      | none => simp [hin] at h | some p =>
        rcases p with ⟨c1', c2'⟩; simp [hin] at h; rcases h with ⟨rfl, rfl, rfl⟩
        have hbx := findMultiInnerPair_sound hin; simp only [Nat.zero_add] at hbx
        have hl : liftAt 1 (d + 1 + c1'.depth) K = liftAt 1 (c1'.depth + 1) (liftAt 1 d K) := by rw [liftAt_add]; exact congrArg (fun k => liftAt 1 k K) (by omega)
        rw [hl] at hbx; rw [matchCtx1_sound hm, hbx]; exact .here

def findMultiPairSub (K : Term) : Nat → Term → Option (Nat × Ctx × Ctx)
  | d, t => match hitMultiOuter K d t with
    | some r => some r | none => match t with
      | var _ => none | lam b => findMultiPairSub K (d + 1) b
      | app f a => match findMultiPairSub K d f with | some r => some r | none => findMultiPairSub K d a
theorem findMultiPairSub_sound {K : Term} {d dd : Nat} {t : Term} {c1 c2 : Ctx} (h : findMultiPairSub K d t = some (dd, c1, c2)) :
    Subterm (MultiHolePairTerm (liftAt 1 dd K) c1 c2) t := by
  induction t generalizing d with
  | var i => unfold findMultiPairSub at h; cases hh : hitMultiOuter K d (var i) with | some r => simp [hh] at h; subst h; exact hitMultiOuter_sound hh | none => simp [hh] at h
  | lam b ih => unfold findMultiPairSub at h; cases hh : hitMultiOuter K d (lam b) with | some r => simp [hh] at h; subst h; exact hitMultiOuter_sound hh | none => simp only [hh] at h; exact .body (ih h)
  | app f a ihf iha => unfold findMultiPairSub at h; cases hh : hitMultiOuter K d (app f a) with
    | some r => simp [hh] at h; subst h; exact hitMultiOuter_sound hh
    | none => simp only [hh] at h; cases hf : findMultiPairSub K d f with | some r => simp [hf] at h; subst h; exact .left (ihf hf) | none => simp only [hf] at h; exact .right (iha h)

def verifyMultiHolePairLoop (t : Term) (preIn : Bool) (preSteps : Nat) (subPath : String)
    (skipRo : Bool) (skipSteps : Nat) (lawIn : Bool) (lawSteps : Nat) (kBits : String) : Bool :=
  if !isLambdaI t then false
  else match parseOpenBlc kBits with
  | none => false
  | some K =>
    let (rK, didLaw) := reduceStrat lawIn lawSteps K
    if !didLaw || (findWLaw 0 rK).isNone then false
    else match followSubPath (if subPath == "-" then [] else subPath.toList) (reduceStrat preIn preSteps (stripAllLams t)).1 with
      | none => false | some sub => (findMultiPairSub K 0 (reduceSkipCtx K skipRo skipSteps (stripAllLams sub))).isSome

theorem verifyMultiHolePairLoop_sound {t : Term} {preIn : Bool} {preSteps : Nat} {subPath : String}
    {skipRo : Bool} {skipSteps : Nat} {lawIn : Bool} {lawSteps : Nat} {kBits : String}
    (h : verifyMultiHolePairLoop t preIn preSteps subPath skipRo skipSteps lawIn lawSteps kBits = true) : ¬ HasNormalForm t := by
  unfold verifyMultiHolePairLoop at h; cases hli : isLambdaI t with
  | false => simp [hli] at h
  | true =>
    simp only [hli, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
    cases hk : parseOpenBlc kBits with
    | none => simp [hk] at h
    | some K =>
      simp only [hk] at h; cases hrk : reduceStrat lawIn lawSteps K with
      | mk rK didLaw =>
        simp only [hrk] at h; cases didLaw with
        | false => simp at h
        | true =>
          simp only [Bool.not_true, Bool.false_or] at h; cases hwl : findWLaw 0 rK with
          | none => simp [hwl] at h
          | some wtri =>
            rcases wtri with ⟨c0, ca, cb⟩; simp only [hwl, Option.isNone_some, Bool.false_eq_true, ↓reduceIte] at h
            cases hsubp : followSubPath (if (subPath == "-") = true then [] else subPath.toList)
                (reduceStrat preIn preSteps (stripAllLams t)).1 with
            | none => rw [hsubp] at h; cases h
            | some sub =>
              rw [hsubp] at h; cases hps : findMultiPairSub K 0 (reduceSkipCtx K skipRo skipSteps (stripAllLams sub)) with
              | none => simp [hps] at h
              | some ptri =>
                rcases ptri with ⟨dd, c1, c2⟩
                have hplusK : Plus K rK := by have hp := reduceStrat_plus (show (reduceStrat lawIn lawSteps K).2 = true by rw [hrk]); rwa [hrk] at hp
                have hrk_eq := findWLaw_sound hwl; simp only [Nat.zero_add] at hrk_eq; rw [hrk_eq] at hplusK
                have hnoSN := MultiHolePairTerm_noSN (HasMultiHolePairLaw.liftAt1_pres ⟨c0, ca, cb, hplusK⟩ dd) c1 c2
                exact lambdaI_subterm_div hli (stripAllLams_subterm t) fun hsn0 =>
                  let hsn1 := hsn0.steps (reduceStrat_steps preIn preSteps (stripAllLams t))
                  let hsn2 := hsn1.subterm ((stripAllLams_subterm sub).trans (followSubPath_subterm hsubp))
                  hnoSN ((hsn2.steps (reduceSkipCtx_steps K skipRo skipSteps (stripAllLams sub))).subterm (findMultiPairSub_sound hps))

-- Compile-time `#guard`s: LID 545200425 (B46_55), W_67, A L(L(m) m) B, and normalizing negative controls
private def chkMpl (bits : String) (pIn : Bool) (pS : Nat) (sp : String) (ro : Bool) (sS : Nat) (lIn : Bool) (lS : Nat) (kB : String) : Bool :=
  match parseOpenBlc bits with | some t => verifyMultiHolePairLoop t pIn pS sp ro sS lIn lS kB | none => false

#guard chkMpl "0100011010000110000111000000111100111100111010" true 5 "-" true 13 false 15
  "01000000011110011110011110011110000111110011111001111100111110011110011110011101001000000011110011110011110011110000111110011111001111100111110011110011110011101010" == true
#guard chkMpl "000001000100000001111001111000011111001111001110100100010000000111100111100001111100111100111010010000011111110011101010100100000001111001111000011111001111001110100100010000000111100111100001111100111100111010010000010001111111001000100000001111001111000011111001111001110100100010000000111100111100001111100111100111010010000011111111111001110101010010000000111100111100001111100111100111010010001000000011110011110000111110011110011101001000001000111111111110010001000000011110011110000111110011110011101001000100000001111001111000011111001111001110100100000111111111111111001110101010010001000000011110011110000111110011110011101001000100000001111001111000011111001111001110100100000111111111111111001110101010100111010101001110101001000000011110011101010" false 0 "-" true 8 false 9
  "01000000011110011110000111110011110011101001000000011110011110000111110011110011101010" == true
#guard chkMpl "0000010000000111100111100001111100111100111010010001000000011110011110000111110011110011101001000001000100010000000111100111100001111100111100111010010000010001000000011110011110000111110011110011101001000001111111111111001110101001110101001000100000001111001111000011111001111001110100100000111111111100111010101001110101001000000011110011101010" false 0 "-" true 18 false 47
  "0100010000000111100111100001111100111100111010010000010001000000011110011110000111110011110011101001000001111111111001110101001110101001000000011110011110000111110011110011101010" == true
#guard chkMpl "0010" false 0 "-" true 8 false 9 "01000000011110011110000111110011110011101001000000011110011110000111110011110011101010" == false
#guard chkMpl "0100000111001110100000011100111010" false 0 "-" true 8 false 9 "01000000011110011110000111110011110011101001000000011110011110000111110011110011101010" == false
#guard chkMpl "000100000001111001111000011111001111001110100100010000000111100111100001111100111100111010010000010001000000011110011110000111110011110011101001000001000100000001111001111000011111001111001110100100000001111001111000011111001111001110101001110101001110101001000000011110011101001000000011110011101010" false 0 "-" true 20 false 9 "01000000011110011110000111110011110011101001000000011110011110000111110011110011101010" == false

end Limb.Theory.BohmLoopMulti
