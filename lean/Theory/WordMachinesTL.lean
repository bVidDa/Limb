import Theory.WordMachinesCore

/-!
WordMachines auxiliary sub-verifiers:
- Mode `TL` (ThreeLayers, Note 42; bounded single-target scheme slated for future generalization;
  closes BLC 44 Row 6).
- Mode `RS` (Restart, Note 45; bounded single-target scheme slated for future generalization;
  closes BLC 44 Row 10).
Zero `sorry`, zero `axiom`, zero `partial`, standard Lean axioms only.
-/
namespace Limb.Theory.WordMachines
open Limb.Trap Limb.Trap.Term Limb.Height Limb.Verify

-- ============================================================================
-- Mode `TL` — ThreeLayers (Note 42; BLC 44 Row 6)
-- Bounded single-target scheme slated for future generalization.
-- ============================================================================
namespace TL

structure Laws where
  f : Term
  g0 : Term
  hf : closed 0 f = true
  hg0 : closed 1 g0 = true
  lawF : ∀ x, HeadPlus (app f x) (app (app x (subst 0 x g0)) x)
  lawG : ∀ x a b c, HeadPlus (app (app (app (subst 0 x g0) a) b) c) (app x (app b c))
def G (L : Laws) (x : Term) : Term := subst 0 x L.g0

inductive TAtom where
  | f
  | box (w : List TAtom)
mutual
  def profileA : TAtom → Nat × Nat
    | .f => (0, 2)
    | .box w => let p := profile w; (p.1 + 1, p.2)
  def profile : List TAtom → Nat × Nat
    | [] => (0, 0)
    | a :: w =>
      let (r1, s1) := profileA a
      let (r2, s2) := profile w
      (max r1 (r2 - s1), s1 + s2)
end
theorem profile_append (w1 w2 : List TAtom) :
    profile (w1 ++ w2) =
      (max (profile w1).1 ((profile w2).1 - (profile w1).2), (profile w1).2 + (profile w2).2) := by
  induction w1 with
  | nil => simp [profile]
  | cons a w1 ih =>
    simp only [List.cons_append, profile, ih]
    rcases profileA a with ⟨r1, s1⟩; rcases profile w1 with ⟨r2, s2⟩; rcases profile w2 with ⟨r3, s3⟩
    simp only [Prod.mk.injEq]; omega
def CompA (L : Laws) : TAtom → Term → Term → Prop
  | .f, s, r => Steps r (app L.f s)
  | .box u, s, r => ∀ y, Comp L u (app s y) (app r y)
where
  Comp (L : Laws) : List TAtom → Term → Term → Prop
    | [], z, r => Steps r z
    | a :: w, z, r => ∃ s, Comp L w z s ∧ CompA L a s r
abbrev Comp (L : Laws) := CompA.Comp L
def Rep (L : Laws) (w : List TAtom) (t : Term) : Prop := ∀ z, Comp L w z (app t z)
theorem Comp_of_steps (L : Laws) {w : List TAtom} {z r1 r2 : Term}
    (s : Steps r1 r2) (h : Comp L w z r2) : Comp L w z r1 := by
  cases w with
  | nil => exact s.trans h
  | cons a _ =>
    obtain ⟨m, hm, ha⟩ := h; refine ⟨m, hm, ?_⟩
    cases a with
    | f => exact s.trans ha
    | box _ => intro y; exact Comp_of_steps L (s.context (fun t => app t y) Beta.left) (ha y)
theorem Comp_steps_z (L : Laws) {w : List TAtom} {z z' r : Term}
    (h : Comp L w z r) (s : Steps z z') : Comp L w z' r := by
  induction w generalizing r with
  | nil => exact h.trans s
  | cons _ _ ih => obtain ⟨m, hm, ha⟩ := h; exact ⟨m, ih hm, ha⟩
theorem Comp_append (L : Laws) {w1 w2 : List TAtom} {z s r : Term}
    (h1 : Comp L w1 s r) (h2 : Comp L w2 z s) : Comp L (w1 ++ w2) z r := by
  induction w1 generalizing r with
  | nil => exact Comp_of_steps L h1 h2
  | cons _ _ ih => obtain ⟨m, hm, ha⟩ := h1; exact ⟨m, ih hm, ha⟩
theorem Comp_split (L : Laws) (w1 w2 : List TAtom) {z q : Term} (hc : Comp L (w1 ++ w2) z q) :
    ∃ m, Comp L w2 z m ∧ Comp L w1 m q := by
  induction w1 generalizing q with
  | nil => exact ⟨q, hc, .refl⟩
  | cons _ _ ih => obtain ⟨m1, hm1, ha⟩ := hc; obtain ⟨m, hm2, hm3⟩ := ih hm1; exact ⟨m, hm2, m1, hm3, ha⟩
theorem Comp_exec (L : Laws) : ∀ (w : List TAtom) (z r : Term) (xs : List Term),
    Comp L w z r → (profile w).1 ≤ xs.length →
    ∃ ys, ys.length = xs.length + (profile w).2 ∧ HeadForce (applyArgs r xs) (applyArgs z ys)
  | [], z, r, xs, h, _ => ⟨xs, by simp [profile], HeadForce.of_steps (steps_applyArgs h xs)⟩
  | .f :: w, z, r, xs, ⟨s, hws, hrf⟩, hle => by
    have hstep : HeadForce (applyArgs r xs) (applyArgs s (G L s :: s :: xs)) :=
      (HeadForce.of_steps (steps_applyArgs hrf xs)).trans ((L.lawF s).applyArgs xs).headForce
    have hle' : (profile w).1 ≤ (G L s :: s :: xs).length := by simp [profile, profileA] at hle ⊢; omega
    obtain ⟨ys, hlen, h2⟩ := Comp_exec L w z s (G L s :: s :: xs) hws hle'
    exact ⟨ys, by simp [profile, profileA] at hlen ⊢; omega, hstep.trans h2⟩
  | .box u :: w, z, r, xs, ⟨s, hws, hrb⟩, hle => by
    have hru : (profile u).1 + 1 ≤ xs.length := by simp [profile, profileA] at hle; omega
    cases xs with
    | nil => simp at hru
    | cons y xs' =>
      obtain ⟨ys1, hlen1, h1⟩ := Comp_exec L u (app s y) (app r y) xs' (hrb y) (by simp at hru; omega)
      have hleW : (profile w).1 ≤ (y :: ys1).length := by simp [profile, profileA] at hle ⊢; omega
      obtain ⟨ys2, hlen2, h2⟩ := Comp_exec L w z s (y :: ys1) hws hleW
      exact ⟨ys2, by simp [profile, profileA] at hlen1 hlen2 ⊢; omega, h1.trans h2⟩
theorem rep_f (L : Laws) : Rep L [.f] L.f := fun z => ⟨z, .refl, .refl⟩
theorem rep_gbox (L : Laws) {w : List TAtom} {t : Term} (ht : Rep L w t) (a : Term) :
    Rep L [.box w] (app (G L t) a) := fun z =>
  ⟨z, .refl, fun y => Comp_of_steps L (L.lawG t a z y).steps (ht (app z y))⟩
def strip? : List TAtom → Option (List TAtom)
  | [] => none
  | .f :: _ => none
  | .box u :: [] => some u
  | .box u :: a :: w => match strip? (a :: w) with | some u' => some (u ++ u') | none => none
theorem strip?_append {w1 w2 u1 u2 : List TAtom}
    (h1 : strip? w1 = some u1) (h2 : strip? w2 = some u2) :
    strip? (w1 ++ w2) = some (u1 ++ u2) := by
  induction w1 generalizing u1 with
  | nil => cases h1
  | cons a w1 ih =>
    cases a with
    | f => cases h1
    | box b =>
      cases w1 with
      | nil =>
        simp only [strip?, Option.some.injEq] at h1; subst h1
        cases w2 with | nil => cases h2 | cons a2 w2' => simp [strip?, h2]
      | cons a1 w1' =>
        simp only [strip?] at h1
        cases hs : strip? (a1 :: w1') with
        | none => simp [hs] at h1
        | some u1' =>
          simp only [hs, Option.some.injEq] at h1; subst h1
          have hrec := ih hs
          simp only [List.cons_append, strip?] at hrec ⊢
          rw [hrec]; simp [List.append_assoc]
theorem strip?_profile {w u : List TAtom} (h : strip? w = some u) :
    (profile u).2 = (profile w).2 ∧ (profile u).1 ≤ (profile w).1 ∧ (profile w).1 ≤ (profile u).1 + 1 := by
  induction w generalizing u with
  | nil => cases h
  | cons a w ih =>
    cases a with
    | f => cases h
    | box b =>
      cases w with
      | nil => simp only [strip?, Option.some.injEq] at h; subst h; simp [profile, profileA]
      | cons a1 w1 =>
        simp only [strip?] at h
        cases hs : strip? (a1 :: w1) with
        | none => simp [hs] at h
        | some u' =>
          simp only [hs, Option.some.injEq] at h; subst h
          obtain ⟨hs2, hle1, hle2⟩ := ih hs
          rw [profile_append]
          show (profile b).2 + (profile u').2 = (profileA (.box b)).2 + (profile (a1 :: w1)).2 ∧
            max (profile b).1 ((profile u').1 - (profile b).2) ≤
              max (profileA (.box b)).1 ((profile (a1 :: w1)).1 - (profileA (.box b)).2) ∧
            max (profileA (.box b)).1 ((profile (a1 :: w1)).1 - (profileA (.box b)).2) ≤
              max (profile b).1 ((profile u').1 - (profile b).2) + 1
          simp only [profileA]; omega
theorem Comp_strip (L : Laws) {r u v : List TAtom} {s t : Term}
    (hs : strip? r = some u) (hc : Comp L r s t) (hv : Rep L v s) : Rep L (u ++ v) t := by
  induction r generalizing u t with
  | nil => cases hs
  | cons a r ih =>
    cases a with
    | f => cases hs
    | box b =>
      obtain ⟨m, hm, hb⟩ := hc
      cases r with
      | nil =>
        simp only [strip?, Option.some.injEq] at hs; subst hs; intro y
        exact Comp_append L (hb y) (Comp_of_steps L (hm.context (fun x => app x y) Beta.left) (hv y))
      | cons a1 r1 =>
        simp only [strip?] at hs
        cases hsr : strip? (a1 :: r1) with
        | none => simp [hsr] at hs
        | some u' =>
          simp only [hsr, Option.some.injEq] at hs; subst hs; intro y; rw [List.append_assoc]
          exact Comp_append L (hb y) (ih hsr hm y)
theorem Comp_unbox (L : Laws) {r u : List TAtom} {s t : Term}
    (hs : strip? r = some u) (hc : Comp L r s t) : ∀ a, Comp L u (app s a) (app t a) := by
  induction r generalizing u t with
  | nil => cases hs
  | cons a r ih =>
    cases a with
    | f => cases hs
    | box b =>
      obtain ⟨m, hm, hb⟩ := hc
      cases r with
      | nil =>
        simp only [strip?, Option.some.injEq] at hs; subst hs; intro x
        exact Comp_steps_z L (hb x) (hm.context (fun q => app q x) Beta.left)
      | cons a1 r1 =>
        simp only [strip?] at hs
        cases hsr : strip? (a1 :: r1) with
        | none => simp [hsr] at hs
        | some u' =>
          simp only [hsr, Option.some.injEq] at hs; subst hs; intro x
          exact Comp_append L (hb x) (ih hsr hm x)
theorem rep_f_boxes (L : Laws) {l u v : List TAtom} {tl : Term}
    (hl : Rep L l tl) (hu : strip? l = some u) (hv : strip? u = some v) :
    ∃ t', Steps (app L.f tl) t' ∧ Rep L (v ++ [.box l]) t' :=
  ⟨app (app tl (G L tl)) tl, (L.lawF tl).steps,
    Comp_strip L hv (Comp_unbox L hu (hl (G L tl)) tl) (rep_gbox L hl tl)⟩
def splitLastF : List TAtom → Option (List TAtom × List TAtom)
  | [] => none
  | a :: w =>
    match splitLastF w with
    | some (p, r) => some (a :: p, r)
    | none => match a with | .f => some ([], w) | .box _ => none
theorem splitLastF_eq {w p r : List TAtom} (h : splitLastF w = some (p, r)) :
    w = p ++ [.f] ++ r := by
  induction w generalizing p r with
  | nil => cases h
  | cons a w ih =>
    simp only [splitLastF] at h
    cases hs : splitLastF w with
    | some pr => simp only [hs, Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h; simp [ih hs]
    | none =>
      simp only [hs] at h; cases a with | f => cases h; rfl | box _ => cases h
theorem round_tl (L : Laws) {w p r u v t j : List TAtom} {tw : Term} {xs : List Term}
    (hw : Rep L w tw) (hsplit : w = p ++ [.f] ++ r)
    (hu : strip? r = some u) (hv : strip? u = some v) (ht : strip? v = some t)
    (hj : v ++ t ++ p = j ++ [.f])
    (hrP : (profile p).1 ≤ xs.length)
    (hrTP : (profile (t ++ p)).1 ≤ xs.length + (profile p).2)
    (hrJ : (profile j).1 ≤ xs.length + (profile p).2 + (profile (t ++ p)).2) :
    let el := u ++ v ++ [.box w]
    let mid := u ++ [.box el]
    let w' := t ++ v ++ t ++ w ++ [.box mid]
    ∃ tw' ys, Rep L w' tw' ∧
      ys.length = xs.length + (profile p).2 + (profile (t ++ p)).2 + (profile j).2 ∧
      HeadStrict (applyArgs (app L.f tw) xs) (applyArgs (app L.f tw') ys) := by
  have h1 : HeadStrict (applyArgs (app L.f tw) xs) (applyArgs (app tw (G L tw)) (tw :: xs)) :=
    ((L.lawF tw).applyArgs xs).headStrict
  have hcompW : Comp L (p ++ ([.f] ++ r)) (G L tw) (app tw (G L tw)) := by
    rw [← List.append_assoc, ← hsplit]; exact hw (G L tw)
  obtain ⟨m1, ⟨tx, hrG, hfm1⟩, hp1⟩ := Comp_split L p ([.f] ++ r) hcompW
  obtain ⟨ys1, hlen1, hpassP⟩ := Comp_exec L p m1 _ (tw :: xs) hp1 (by simp; omega)
  cases ys1 with
  | nil => simp at hlen1; omega
  | cons a0 ys1' =>
    have hlen1' : ys1'.length = xs.length + (profile p).2 := by simp at hlen1; omega
    have hstep2 : HeadForce (applyArgs m1 (a0 :: ys1'))
        (applyArgs (app (app (app tx (G L tx)) tx) a0) ys1') :=
      (HeadForce.of_steps (steps_applyArgs hfm1 (a0 :: ys1'))).trans ((L.lawF tx).applyArgs (a0 :: ys1')).headForce
    have htxG : Rep L (v ++ [.box w]) (app tx (G L tx)) :=
      Comp_strip L hv (Comp_unbox L hu hrG (G L tx)) (rep_gbox L hw (G L tx))
    have hsw : strip? (v ++ [.box w]) = some (t ++ w) := strip?_append ht rfl
    have htwComp : Comp L ((t ++ p) ++ ([.f] ++ r)) (app tx a0) (app (app (app tx (G L tx)) tx) a0) := by
      have hc := Comp_unbox L hsw (htxG tx) a0; rw [hsplit] at hc; simpa [List.append_assoc] using hc
    have htxa0 : Rep L (v ++ [.box w]) (app tx a0) :=
      Comp_strip L hv (Comp_unbox L hu hrG a0) (rep_gbox L hw a0)
    obtain ⟨m2, ⟨tL, hrL, hfm2⟩, htp2⟩ := Comp_split L (t ++ p) ([.f] ++ r) htwComp
    have htL : Rep L (u ++ v ++ [.box w]) tL := by simpa [List.append_assoc] using Comp_strip L hu hrL htxa0
    obtain ⟨ys2, hlen2, hpassTP⟩ := Comp_exec L (t ++ p) m2 _ ys1' htp2 (by omega)
    have hstep3 : HeadForce (applyArgs m2 ys2) (applyArgs (app (app tL (G L tL)) tL) ys2) :=
      (HeadForce.of_steps (steps_applyArgs hfm2 ys2)).trans ((L.lawF tL).applyArgs ys2).headForce
    have hsL : strip? (u ++ v ++ [.box w]) = some (v ++ t ++ w) := by
      simpa [List.append_assoc] using strip?_append (strip?_append hv ht) (show strip? [.box w] = some w from rfl)
    have hvtComp : Comp L (j ++ ([.f] ++ ([.f] ++ r))) (app (G L tL) tL) (app (app tL (G L tL)) tL) := by
      have hc := Comp_unbox L hsL (htL (G L tL)) tL
      have heq : v ++ t ++ w = j ++ ([.f] ++ ([.f] ++ r)) := by
        rw [hsplit]; have : v ++ t ++ (p ++ [.f] ++ r) = (v ++ t ++ p) ++ ([.f] ++ r) := by simp [List.append_assoc]
        rw [this, hj]; simp [List.append_assoc]
      rw [heq] at hc; exact hc
    obtain ⟨m3, ⟨m4, ⟨tM, hrM, hfm4⟩, hfm3⟩, hj3⟩ := Comp_split L j ([.f] ++ ([.f] ++ r)) hvtComp
    have htM : Rep L (u ++ [.box (u ++ v ++ [.box w])]) tM := Comp_strip L hu hrM (rep_gbox L htL tL)
    obtain ⟨ys3, hlen3, hpassJ⟩ := Comp_exec L j m3 _ ys2 hj3 (by omega)
    have hsM1 : strip? (u ++ [.box (u ++ v ++ [.box w])]) = some (v ++ (u ++ v ++ [.box w])) := strip?_append hv rfl
    have hsM2 : strip? (v ++ (u ++ v ++ [.box w])) = some (t ++ (v ++ t ++ w)) := strip?_append ht hsL
    obtain ⟨tw', stw', htw'⟩ := rep_f_boxes L htM hsM1 hsM2
    have htw'' : Rep L (t ++ v ++ t ++ w ++ [.box (u ++ [.box (u ++ v ++ [.box w])])]) tw' := by
      simpa [List.append_assoc] using htw'
    have hfinal : Steps (applyArgs m3 ys3) (applyArgs (app L.f tw') ys3) :=
      steps_applyArgs (hfm3.trans ((hfm4.trans stw').context (fun x => app L.f x) Beta.right)) ys3
    exact ⟨tw', ys3, htw'', by omega,
      h1.trans_force (((hpassP.trans hstep2).trans (hpassTP.trans hstep3)).trans
        (hpassJ.trans (HeadForce.of_steps hfinal)))⟩
def tlInv (w : List TAtom) (m : Nat) : Bool :=
  match splitLastF w with
  | some (p, r) =>
    match strip? r with
    | some u => match strip? u with
      | some v => match strip? v with
        | some t =>
          !t.isEmpty && (match p.getLast? with | some .f => true | _ => false) &&
          (profile p).1 ≤ m && (profile t).1 ≤ m && (profile w).1 ≤ m
        | none => false
      | none => false
    | none => false
  | none => false
theorem profile_getLast_f {w : List TAtom} (h : w.getLast? = some .f) :
    w = w.dropLast ++ [.f] ∧ 2 ≤ (profile w).2 := by
  induction w with
  | nil => simp at h
  | cons a w ih =>
    cases w with
    | nil => simp only [List.getLast?_singleton, Option.some.injEq] at h; subst h; simp [profile, profileA]
    | cons b w' =>
      obtain ⟨heq, hs⟩ := ih (by simpa using h)
      refine ⟨?_, ?_⟩
      · simp only [List.dropLast_cons_of_ne_nil (List.cons_ne_nil b w'), List.cons_append]; exact congrArg (a :: ·) heq
      · show 2 ≤ (profileA a).2 + (profile (b :: w')).2; omega
theorem tlInv_step (L : Laws) {w : List TAtom} {tw : Term} {xs : List Term}
    (hw : Rep L w tw) (hinv : tlInv w xs.length = true) :
    ∃ w' tw' ys, Rep L w' tw' ∧ tlInv w' ys.length = true ∧
      HeadStrict (applyArgs (app L.f tw) xs) (applyArgs (app L.f tw') ys) := by
  unfold tlInv at hinv
  cases hsp : splitLastF w with
  | none => simp [hsp] at hinv
  | some pr =>
    rcases pr with ⟨p, r⟩; simp only [hsp] at hinv
    cases hu : strip? r with
    | none => simp [hu] at hinv
    | some u =>
      simp only [hu] at hinv
      cases hv : strip? u with
      | none => simp [hv] at hinv
      | some v =>
        simp only [hv] at hinv
        cases ht : strip? v with
        | none => simp [ht] at hinv
        | some t =>
          simp only [ht, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hinv
          obtain ⟨⟨⟨⟨htne, hplast_b⟩, hrP⟩, hrT⟩, hrW⟩ := hinv
          have hplast : p.getLast? = some .f := by
            cases hg : p.getLast? with
            | none => simp [hg] at hplast_b
            | some a => cases a with | f => rfl | box _ => simp [hg] at hplast_b
          have hw_eq := splitLastF_eq hsp
          obtain ⟨hp_eq, hsP⟩ := profile_getLast_f hplast
          let j := v ++ t ++ p.dropLast
          have hj : v ++ t ++ p = j ++ [.f] := by
            have h1 : v ++ t ++ p = v ++ t ++ (p.dropLast ++ [.f]) := congrArg (v ++ t ++ ·) hp_eq
            simpa [j, List.append_assoc] using h1
          have hst := strip?_profile ht; have hsv := strip?_profile hv; have hsu := strip?_profile hu
          have hrTP : (profile (t ++ p)).1 ≤ xs.length + (profile p).2 := by rw [profile_append]; omega
          have hrJ : (profile j).1 ≤ xs.length + (profile p).2 + (profile (t ++ p)).2 := by
            have h1 : (profile (j ++ [.f])).1 = (profile j).1 := by
              rw [profile_append]; simp [profile, profileA]
            rw [← hj, profile_append, profile_append] at h1
            omega
          obtain ⟨tw', ys, htw', hyslen, hstrict⟩ := round_tl L hw hw_eq hu hv ht hj hrP hrTP hrJ
          let el := u ++ v ++ [.box w]
          let mid := u ++ [.box el]
          let w' := t ++ v ++ t ++ w ++ [.box mid]
          refine ⟨w', tw', ys, htw', ?_, hstrict⟩
          have hr_noF : splitLastF r = none := by
            have aux : ∀ r0 u0, strip? r0 = some u0 → splitLastF r0 = none := by
              intro r0
              induction r0 with
              | nil => intros; rfl
              | cons a r' ih =>
                intro u0 hu0
                cases a with
                | f => cases hu0
                | box _ =>
                  cases r' with
                  | nil => rfl
                  | cons a1 r1 =>
                    simp only [strip?] at hu0
                    cases hs1 : strip? (a1 :: r1) with
                    | none => simp [hs1] at hu0
                    | some u' =>
                      have hrec := ih u' hs1
                      unfold splitLastF; rw [hrec]
            exact aux r u hu
          have hsplit_app : ∀ a b, splitLastF b = none → splitLastF (a ++ [.f] ++ b) = some (a, b) := by
            intro a b hb
            induction a with
            | nil => simp [splitLastF, hb]
            | cons _ _ ih => simp only [List.cons_append, splitLastF]; rw [ih]
          have hrm_noF : splitLastF (r ++ [.box mid]) = none := by
            have h1 : ∀ a b, splitLastF a = none → splitLastF b = none → splitLastF (a ++ b) = none := by
              intro a b ha hb
              induction a with
              | nil => exact hb
              | cons x a ih =>
                simp only [splitLastF] at ha
                cases hs : splitLastF a with
                | some _ => simp [hs] at ha
                | none => simp only [hs] at ha; cases x with | f => cases ha | box _ => simp [splitLastF, ih hs]
            exact h1 r [.box mid] hr_noF rfl
          have hsp' : splitLastF w' = some (t ++ v ++ t ++ p, r ++ [.box mid]) := by
            have : w' = (t ++ v ++ t ++ p) ++ [.f] ++ (r ++ [.box mid]) := by simp [w', hw_eq, List.append_assoc]
            rw [this]; exact hsplit_app _ _ hrm_noF
          have hu' := strip?_append hu (show strip? [.box mid] = some mid from rfl)
          have hv' : strip? (u ++ mid) = some (v ++ v ++ el) := by
            simpa [mid, List.append_assoc] using strip?_append hv (strip?_append hv rfl)
          have ht' : strip? (v ++ v ++ el) = some (t ++ t ++ v ++ t ++ w) := by
            simpa [el, List.append_assoc] using
              strip?_append (strip?_append ht ht) (strip?_append (strip?_append hv ht) rfl)
          unfold tlInv; simp only [hsp', hu', hv', ht', Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq]
          have hp'_last : (t ++ v ++ t ++ p).getLast? = some .f := by
            rw [List.getLast?_append, hplast]; rfl
          have ht'_ne : (t ++ t ++ v ++ t ++ w).isEmpty = false := by cases t with | nil => simp at htne | cons _ _ => rfl
          have hsJ : 2 ≤ (profile (t ++ p)).2 := by rw [profile_append]; omega
          have hrP' : (profile (t ++ v ++ t ++ p)).1 ≤ ys.length := by rw [profile_append, profile_append, profile_append]; omega
          have hrT' : (profile (t ++ t ++ v ++ t ++ w)).1 ≤ ys.length := by
            rw [profile_append, profile_append, profile_append, profile_append]; omega
          have hrEl : (profile el).1 ≤ xs.length + 2 := by
            simp only [el]; rw [profile_append, profile_append]; simp [profile, profileA]; omega
          have hrMid : (profile mid).1 ≤ xs.length + 3 := by
            simp only [mid]; rw [profile_append]; simp [profile, profileA]; omega
          have hrW' : (profile w').1 ≤ ys.length := by
            simp only [w']; rw [profile_append, profile_append, profile_append, profile_append]
            simp only [profile, profileA]; omega
          exact ⟨⟨⟨⟨ht'_ne, by rw [hp'_last]⟩, hrP'⟩, hrT'⟩, hrW'⟩
theorem tlInv_noStops (L : Laws) {w : List TAtom} {tw : Term} {xs : List Term}
    (hw : Rep L w tw) (hinv : tlInv w xs.length = true) : NoStops (applyArgs (app L.f tw) xs) :=
  HeadStrict.noStops_chain
    (α := { s : List TAtom × Term × List Term // Rep L s.1 s.2.1 ∧ tlInv s.1 s.2.2.length = true })
    (fun s => applyArgs (app L.f s.1.2.1) s.1.2.2)
    (fun ⟨⟨_, _, _⟩, hw0, hi0⟩ => by
      obtain ⟨w', tw', ys, hw', hi', hs⟩ := tlInv_step L hw0 hi0
      exact ⟨⟨(w', tw', ys), hw', hi'⟩, hs⟩)
    ⟨(w, tw, xs), hw, hinv⟩
theorem rep_ff_tl (L : Laws) :
    ∃ tw0, Steps (app L.f L.f) tw0 ∧ Rep L [.f, .box [.box [.box [.f]]]] tw0 := by
  let b1 := app (G L L.f) L.f
  let b2 := app (G L b1) b1
  let b3 := app (G L b2) b2
  have s1 := (L.lawF L.f).steps
  have s2 := ((L.lawF (G L L.f)).steps.context (fun x => app x L.f) Beta.left).trans
    (L.lawG L.f (G L (G L L.f)) (G L L.f) L.f).steps
  have s3 := (L.lawF b1).steps.trans (L.lawG L.f L.f (G L b1) b1).steps
  have s4 := (L.lawF b2).steps.trans (L.lawG b1 b1 (G L b2) b2).steps
  have hb1 : Rep L [.box [.f]] b1 := rep_gbox L (rep_f L) L.f
  have hb3 : Rep L [.box [.box [.box [.f]]]] b3 := rep_gbox L (rep_gbox L hb1 b1) b2
  exact ⟨app b1 b3, s1.trans (s2.trans (s3.trans s4)),
    Comp_strip L (r := [.box [.f]]) (u := [.f]) rfl (hb1 b3) hb3⟩
theorem noStops_fff_tl (L : Laws) (xs : List Term) :
    NoStops (applyArgs (app L.f (app L.f L.f)) xs) := by
  obtain ⟨tw0, stw0, htw0⟩ := rep_ff_tl L
  let w0 : List TAtom := [.f, .box [.box [.box [.f]]]]
  obtain ⟨tw1, ys1, htw1, hyslen, hstrict⟩ := round_tl L htw0 (w := w0) (p := [])
    (r := [.box [.box [.box [.f]]]]) (u := [.box [.box [.f]]]) (v := [.box [.f]])
    (t := [.f]) (j := [.box [.f]]) rfl rfl rfl rfl rfl
    (by simp [profile]) (by simp [profile, profileA]) (by simp [profile, profileA])
  have hinv1 : tlInv ([.f] ++ [.box [.f]] ++ [.f] ++ w0 ++
      [.box ([.box [.box [.f]]] ++ [.box ([.box [.box [.f]]] ++ [.box [.f]] ++ [.box w0])])])
      ys1.length = true := by
    have hge : 4 ≤ ys1.length := by simp [profile, profileA] at hyslen; omega
    unfold tlInv; simp [w0, splitLastF, strip?, profile, profileA]
  exact ((HeadForce.of_steps (steps_applyArgs (stw0.context (fun x => app L.f x) Beta.right) xs)).trans
    hstrict.toForce).noStops (tlInv_noStops L htw1 hinv1)
def verifyTL (t : Term) (cut outer inner : Nat) : Bool :=
  if outer == 0 || inner == 0 || cut > 32 || outer > 32 || inner > 32 then false
  else match walkHead cut t with
  | none => false
  | some u =>
    let p := splitApps u
    match p.2 with
    | app f1 f2 :: _ =>
      if f1 == p.1 && f2 == p.1 && closed 0 p.1 then
        match walkHead outer (app p.1 (var 0)) with
        | some (app (app (var 0) g0) (var 0)) =>
          if closed 1 g0 then
            walkHead inner (app (app (app g0 (var 1)) (var 2)) (var 3)) ==
              some (app (var 0) (app (var 2) (var 3)))
          else false
        | _ => false
      else false
    | _ => false
theorem verifyTL_sound {t : Term} {cut outer inner : Nat}
    (h : verifyTL t cut outer inner = true) : ¬ HasNormalForm t := by
  unfold verifyTL at h
  split at h; · cases h
  rename_i hbounds
  have houtPos : 0 < outer := by cases outer with | zero => simp at hbounds | succ _ => exact Nat.zero_lt_succ _
  have hinPos : 0 < inner := by cases inner with | zero => simp at hbounds | succ _ => exact Nat.zero_lt_succ _
  cases hcut : walkHead cut t with
  | none => simp [hcut] at h
  | some u =>
    simp only [hcut] at h
    have hsp := splitApps_eq u
    generalize hs : splitApps u = p at h hsp
    rcases p with ⟨f, args⟩; simp only [] at h hsp
    cases args with
    | nil => simp at h
    | cons a0 rest =>
      cases a0 with
      | var _ => simp at h
      | lam _ => simp at h
      | app f1 f2 =>
        simp only [] at h
        split at h
        · rename_i hfc
          simp only [Bool.and_eq_true, beq_iff_eq] at hfc
          obtain ⟨⟨hf1, hf2⟩, hfcl⟩ := hfc
          rw [hf1, hf2] at hsp
          cases hout : walkHead outer (app f (var 0)) with
          | none => simp [hout] at h
          | some v =>
            simp only [hout] at h
            cases v with
            | var _ => simp at h
            | lam _ => simp at h
            | app v1 v2 =>
              cases v1 with
              | var _ => simp at h
              | lam _ => simp at h
              | app x0t g0 =>
                cases x0t with
                | lam _ => simp at h
                | app _ _ => simp at h
                | var i0 =>
                  cases i0 with
                  | succ _ => simp at h
                  | zero =>
                    cases v2 with
                    | lam _ => simp at h
                    | app _ _ => simp at h
                    | var j0 =>
                      cases j0 with
                      | succ _ => simp at h
                      | zero =>
                        simp only [] at h
                        split at h
                        · rename_i hg0
                          have hin : walkHead inner (app (app (app g0 (var 1)) (var 2)) (var 3)) =
                              some (app (var 0) (app (var 2) (var 3))) := by simpa [beq_iff_eq] using h
                          let L : Laws := {
                            f := f, g0 := g0, hf := hfcl, hg0 := hg0
                            lawF := fun x => by
                              have s := headPlus_subst (walkHead_plus houtPos hout) 0 x
                              simp only [subst, Nat.lt_irrefl, ite_false, ite_true,
                                closed_subst (Nat.le_refl 0) hfcl] at s; exact s
                            lawG := fun x a b c => by
                              have s := headPlus_subst (headPlus_subst (headPlus_subst (headPlus_subst
                                (walkHead_plus hinPos hin) 3 (lift0 3 c)) 2 (lift0 2 b)) 1 (lift0 1 a)) 0 x
                              simp only [subst, Nat.lt_irrefl, ite_false, ite_true,
                                show 0 < 3 by omega, show 1 < 3 by omega, show 2 < 3 by omega,
                                show 0 < 2 by omega, show 1 < 2 by omega, show 0 < 1 by omega,
                                closed_subst (show 1 ≤ 3 by omega) hg0,
                                closed_subst (show 1 ≤ 2 by omega) hg0,
                                closed_subst (Nat.le_refl 1) hg0] at s
                              have hc' : subst 0 x (subst 1 (lift0 1 a) (subst 2 (lift0 2 b) (lift0 3 c))) = c := by
                                rw [subst_lift0 2 _ c, subst_lift0 1 _ c, subst_lift0 0 _ c]; rfl
                              have hb' : subst 0 x (subst 1 (lift0 1 a) (lift0 2 b)) = b := by
                                rw [subst_lift0 1 _ b, subst_lift0 0 _ b]; rfl
                              have ha' : subst 0 x (lift0 1 a) = a := subst_lift0 0 _ a
                              rw [hc', hb', ha'] at s; exact s
                          }
                          have hno : NoStops u := by rw [← hsp]; exact noStops_fff_tl L rest
                          exact ((HeadForce.of_steps (walkHead_steps hcut)).noStops hno).noNormalForm
                        · cases h
        · cases h

end TL

end Limb.Theory.WordMachines
