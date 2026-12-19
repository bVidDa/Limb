import Theory.WordMachinesCore

/-!
Mode `RS` — Restart (Note 45; BLC 44 Row 10).
Bounded single-target scheme slated for future generalization.
Zero `sorry`, zero `axiom`, zero `partial`, standard Lean axioms only.
-/
namespace Limb.Theory.WordMachines
open Limb.Trap Limb.Trap.Term Limb.Height Limb.Verify

namespace RS
open Limb.Theory.LambdaI

theorem plus_steps {t u : Term} (p : Plus t u) : Steps t u := by
  induction p with
  | single h => exact .next h .refl
  | step h _ ih => exact .next h ih

def Ccomb (y : Term) : Term := lam (lam (app (lift0 2 y) (app (var 1) (var 0))))
def comp2 (u v : Term) : Term := lam (app (lift 0 u) (app (lift 0 v) (var 0)))

theorem Ccomb_step (u v : Term) : Beta (app (Ccomb u) v) (comp2 u v) := by
  have h : subst 0 v (lam (app (lift0 2 u) (app (var 1) (var 0)))) = comp2 u v := by
    simp only [subst, comp2, Nat.lt_irrefl, ite_false, ite_true, show 0 < 1 by omega,
      show 1 - 1 = 0 by rfl, subst_lift0 1 (lift 0 v) u]; rfl
  rw [← h]; exact .root

theorem comp2_step (u v z : Term) : Beta (app (comp2 u v) z) (app u (app v z)) := by
  have h : subst 0 z (app (lift 0 u) (app (lift 0 v) (var 0))) = app u (app v z) := by
    simp only [subst, sub_lift, Nat.lt_irrefl, ite_false, ite_true]
  rw [← h]; exact .root

structure Laws where
  f : Term
  t0 : Term
  hf : closed 0 f = true
  ht0 : closed 1 t0 = true
  lawF : ∀ x, Plus (app f x) (app (app x (subst 0 x t0)) x)
  lawT : ∀ x y, Plus (app (subst 0 x t0) y) (app x (Ccomb y))

def T (L : Laws) (x : Term) : Term := subst 0 x L.t0

inductive RAtom where
  | f
  | b
  | box (w : List RAtom)

inductive RRep (L : Laws) : List RAtom → Term → Prop where
  | f : RRep L [.f] L.f
  | t : RRep L w u → RRep L (w ++ [.b]) (T L u)
  | box : RRep L w u → RRep L [.box w] (Ccomb u)
  | comp : RRep L w1 u1 → RRep L w2 u2 → RRep L (w1 ++ w2) (comp2 u1 u2)

def hasF : List RAtom → Bool
  | [] => false
  | .f :: _ => true
  | _ :: w => hasF w

theorem hasF_append (a b : List RAtom) : hasF (a ++ b) = (hasF a || hasF b) := by
  induction a with
  | nil => rfl
  | cons c _ ih => cases c <;> simp [hasF, ih]

def actS : List RAtom → List RAtom → List RAtom
  | [], x => x
  | .b :: s, x => [.box (actS s x)]
  | .box u :: s, x => u ++ actS s x
  | .f :: s, x => actS s x

theorem actS_append (s1 s2 x : List RAtom) : actS (s1 ++ s2) x = actS s1 (actS s2 x) := by
  induction s1 with
  | nil => rfl
  | cons a _ ih => cases a <;> simp [actS, ih]

theorem eval_noF (L : Laws) {w x : List RAtom} {t tx : Term}
    (hr : RRep L w t) (hnf : hasF w = false) (hx : RRep L x tx) :
    ∃ tx', Steps (app t tx) tx' ∧ RRep L (actS w x) tx' := by
  induction hr generalizing x tx with
  | f => simp [hasF] at hnf
  | @t w0 u _ ih =>
    have hnf0 : hasF w0 = false := by rw [hasF_append] at hnf; simp [hasF] at hnf; exact hnf
    obtain ⟨tx', s1, hr'⟩ := ih hnf0 (.box hx)
    refine ⟨tx', (plus_steps (L.lawT u tx)).trans s1, ?_⟩
    rw [actS_append]; exact hr'
  | box hu =>
    exact ⟨comp2 _ tx, Steps.next (Ccomb_step _ tx) .refl, .comp hu hx⟩
  | @comp w1 u1 w2 u2 _ _ ih1 ih2 =>
    rw [hasF_append, Bool.or_eq_false_iff] at hnf
    obtain ⟨tx2, s2, hr2⟩ := ih2 hnf.2 hx
    obtain ⟨tx1, s1, hr1⟩ := ih1 hnf.1 hr2
    refine ⟨tx1, (Steps.next (comp2_step u1 u2 tx) (s2.context (fun q => app u1 q) Beta.right)).trans s1, ?_⟩
    rw [actS_append]; exact hr1

def splitLastF : List RAtom → Option (List RAtom × List RAtom)
  | [] => none
  | a :: w =>
    match splitLastF w with
    | some (p, s) => some (a :: p, s)
    | none => match a with | .f => some ([], w) | _ => none

theorem splitLastF_none_hasF {w : List RAtom} (hs : splitLastF w = none) : hasF w = false := by
  induction w with
  | nil => rfl
  | cons c w' ih =>
    simp only [splitLastF] at hs
    cases hs' : splitLastF w' with
    | some _ => simp [hs'] at hs
    | none => simp only [hs'] at hs; cases c with | f => cases hs | b => exact ih hs' | box _ => exact ih hs'

theorem splitLastF_spec {w p s : List RAtom} (h : splitLastF w = some (p, s)) :
    w = p ++ [.f] ++ s ∧ hasF s = false := by
  induction w generalizing p s with
  | nil => cases h
  | cons a w ih =>
    simp only [splitLastF] at h
    cases hs : splitLastF w with
    | some ps =>
      simp only [hs, Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
      obtain ⟨heq, hnf⟩ := ih hs; exact ⟨by simp [heq], hnf⟩
    | none =>
      simp only [hs] at h
      cases a with
      | f => simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h; exact ⟨rfl, splitLastF_none_hasF hs⟩
      | b => cases h
      | box _ => cases h

theorem hasF_true_splitLastF {w : List RAtom} (h : hasF w = true) :
    ∃ p s, splitLastF w = some (p, s) := by
  induction w with
  | nil => simp [hasF] at h
  | cons a w ih =>
    cases hs : splitLastF w with
    | some ps => exact ⟨a :: ps.1, ps.2, by simp [splitLastF, hs]⟩
    | none =>
      cases a with
      | f => exact ⟨[], w, by simp [splitLastF, hs]⟩
      | b => simp [hasF] at h; obtain ⟨p, s, hp⟩ := ih h; rw [hs] at hp; cases hp
      | box _ => simp [hasF] at h; obtain ⟨p, s, hp⟩ := ih h; rw [hs] at hp; cases hp

theorem splitLastF_uniq {a1 b1 a2 b2 : List RAtom}
    (heq : a1 ++ [.f] ++ b1 = a2 ++ [.f] ++ b2) (hb1 : hasF b1 = false) (hb2 : hasF b2 = false) :
    b1 = b2 := by
  have hrev := congrArg List.reverse heq
  simp only [List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append,
    List.append_assoc] at hrev
  have hnf_rev : ∀ l, hasF l = false → RAtom.f ∉ l.reverse := by
    intro l hl; rw [List.mem_reverse]
    induction l with
    | nil => simp | cons c _ ihl => cases c with | f => simp [hasF] at hl | b => simp [ihl hl] | box _ => simp [ihl hl]
  have hgo : ∀ (x1 y1 x2 y2 : List RAtom),
      x1 ++ (.f :: y1) = x2 ++ (.f :: y2) → RAtom.f ∉ x1 → RAtom.f ∉ x2 → x1 = x2 := by
    intro x1
    induction x1 with
    | nil =>
      intro y1 x2 y2 he _ hx2
      cases x2 with | nil => rfl | cons _ _ => simp at he; exact False.elim (hx2 (he.1 ▸ List.Mem.head _))
    | cons _ _ ihx =>
      intro y1 x2 y2 he hx1 hx2
      cases x2 with
      | nil => simp at he; exact False.elim (hx1 (he.1.symm ▸ List.Mem.head _))
      | cons _ _ =>
        simp only [List.cons_append, List.cons.injEq] at he
        rw [he.1, ihx y1 _ y2 he.2 (fun hm => hx1 (.tail _ hm)) (fun hm => hx2 (.tail _ hm))]
  have hxr := hgo b1.reverse a1.reverse b2.reverse a2.reverse hrev (hnf_rev b1 hb1) (hnf_rev b2 hb2)
  have := congrArg List.reverse hxr; simpa using this

theorem eval_hasF (L : Laws) {w p s x : List RAtom} {t tx : Term}
    (hr : RRep L w t) (hw : w = p ++ [.f] ++ s) (hnf : hasF s = false) (hx : RRep L x tx) :
    ∃ tx' v, Steps (app t tx) v ∧ Subterm (app L.f tx') v ∧ RRep L (actS s x) tx' := by
  induction hr generalizing p s x tx with
  | f =>
    cases p with | nil => cases hw; exact ⟨tx, app L.f tx, .refl, .here, hx⟩ | cons _ p' => cases p' <;> cases hw
  | @t w0 u _ ih =>
    cases hsr : s.reverse with
    | nil =>
      have hsn : s = [] := by have := congrArg List.reverse hsr; simpa using this
      rw [hsn, List.append_nil] at hw
      have h1 := List.append_inj_right' hw rfl
      cases h1
    | cons last srev =>
      have hs_eq : s = srev.reverse ++ [last] := by have := congrArg List.reverse hsr; simpa using this
      have hw' : w0 ++ [.b] = (p ++ [.f] ++ srev.reverse) ++ [last] := by rw [hw, hs_eq]; simp [List.append_assoc]
      have hlast : last = .b := by have h2 := List.append_inj_right' hw' rfl; cases h2; rfl
      subst hlast
      have hw0 : w0 = p ++ [.f] ++ srev.reverse := List.append_inj_left' hw' rfl
      have hnf0 : hasF srev.reverse = false := by rw [hs_eq, hasF_append] at hnf; simp [hasF] at hnf; exact hnf
      obtain ⟨tx', v, s1, hsub, hr'⟩ := ih hw0 hnf0 (.box hx)
      refine ⟨tx', v, (plus_steps (L.lawT u tx)).trans s1, hsub, ?_⟩
      rw [hs_eq, actS_append]; exact hr'
  | box _ =>
    cases p with
    | nil => cases hw
    | cons _ p' => cases p' <;> cases hw
  | @comp w1 u1 w2 u2 hw1 hw2 ih1 ih2 =>
    cases h2f : hasF w2 with
    | true =>
      obtain ⟨p2, s2, hsp2⟩ := hasF_true_splitLastF h2f
      obtain ⟨hw2_eq, hnf2⟩ := splitLastF_spec hsp2
      have hs_eq : s2 = s :=
        (splitLastF_uniq (a1 := p) (b1 := s) (a2 := w1 ++ p2) (b2 := s2)
          (by rw [← hw, hw2_eq]; simp [List.append_assoc]) hnf hnf2).symm
      subst hs_eq
      obtain ⟨tx', v2, sv2, hsub2, hr'⟩ := ih2 hw2_eq hnf2 hx
      exact ⟨tx', app u1 v2, Steps.next (comp2_step u1 u2 tx) (sv2.context (fun q => app u1 q) Beta.right),
        .right hsub2, hr'⟩
    | false =>
      have hlen : w2.length ≤ s.length := by
        by_cases hle : w2.length ≤ s.length
        · exact hle
        · exfalso
          have htot : (w1 ++ w2).length = (p ++ [RAtom.f] ++ s).length := congrArg List.length hw
          have hidx : p.length < (w1 ++ w2).length := by simp at htot ⊢; omega
          have hge : w1.length ≤ p.length := by simp at htot; omega
          have hf_at : (w1 ++ w2)[p.length]'hidx = RAtom.f := by
            have h1 : (p ++ [RAtom.f] ++ s)[p.length]'(by simp) = RAtom.f := by
              simp [List.getElem_append_right]
            simp only [hw]; exact h1
          rw [List.getElem_append_right hge] at hf_at
          have hmem : RAtom.f ∈ w2 := by rw [← hf_at]; exact List.getElem_mem _
          have hbad : ∀ l, hasF l = false → RAtom.f ∉ l := by
            intro l hl; induction l with
            | nil => simp | cons c _ ihl => cases c with | f => simp [hasF] at hl | b => simp [ihl hl] | box _ => simp [ihl hl]
          exact hbad w2 h2f hmem
      let s1 := s.take (s.length - w2.length)
      have hs_eq : s = s1 ++ w2 ∧ w1 = p ++ [RAtom.f] ++ s1 := by
        have htot : (w1 ++ w2).length = (p ++ [RAtom.f] ++ s).length := congrArg List.length hw
        have hdrop : s.drop (s.length - w2.length) = w2 := by
          have h1 := congrArg (List.drop w1.length) hw
          rw [List.drop_left] at h1
          have h2 : w1.length = (p ++ [RAtom.f]).length + (s.length - w2.length) := by simp at htot ⊢; omega
          have h3 : (p ++ [RAtom.f]).length ≤ w1.length := by omega
          rw [List.drop_append, List.drop_eq_nil_of_le h3, List.nil_append] at h1
          have h4 : w1.length - (p ++ [RAtom.f]).length = s.length - w2.length := by omega
          rw [h4] at h1; exact h1.symm
        have hss : s = s1 ++ w2 := by rw [← hdrop]; exact (List.take_append_drop _ s).symm
        have hw1' : w1 ++ w2 = (p ++ [RAtom.f] ++ s1) ++ w2 := by rw [hw, hss]; simp [List.append_assoc]
        exact ⟨hss, List.append_inj_left' hw1' rfl⟩
      have hnf1 : hasF s1 = false := by
        rw [hs_eq.1, hasF_append, Bool.or_eq_false_iff] at hnf; exact hnf.1
      obtain ⟨tx2, s2, hr2⟩ := eval_noF L hw2 h2f hx
      obtain ⟨tx', v1, sv1, hsub1, hr'⟩ := ih1 hs_eq.2 hnf1 hr2
      refine ⟨tx', v1, (Steps.next (comp2_step u1 u2 tx) (s2.context (fun q => app u1 q) Beta.right)).trans sv1, hsub1, ?_⟩
      rw [hs_eq.1, actS_append]; exact hr'

def stripR? : List RAtom → Option (List RAtom)
  | [] => none
  | .box u :: [] => some u
  | .box u :: a :: w => match stripR? (a :: w) with | some u' => some (u ++ u') | none => none
  | _ => none

theorem stripR?_hasF {w v : List RAtom} (h : stripR? w = some v) : hasF w = false := by
  induction w generalizing v with
  | nil => cases h
  | cons a w ih =>
    cases a with
    | f => cases h | b => cases h
    | box _ =>
      cases w with | nil => rfl | cons a1 w1 =>
        simp only [stripR?] at h
        cases h1 : stripR? (a1 :: w1) with | none => simp [h1] at h | some v' => exact ih h1

theorem stripR?_actS {w v : List RAtom} (h : stripR? w = some v) (x : List RAtom) :
    actS w x = v ++ x := by
  induction w generalizing v with
  | nil => cases h
  | cons a w ih =>
    cases a with
    | f => cases h | b => cases h
    | box u =>
      cases w with
      | nil => simp only [stripR?, Option.some.injEq] at h; subst h; rfl
      | cons a1 w1 =>
        simp only [stripR?] at h
        cases h1 : stripR? (a1 :: w1) with
        | none => simp [h1] at h
        | some v' => simp only [h1, Option.some.injEq] at h; subst h; simp [actS, ih h1, List.append_assoc]

theorem eval_stripR (L : Laws) {w v x : List RAtom} {t tx : Term}
    (hr : RRep L w t) (hs : stripR? w = some v) (hx : RRep L x tx) :
    ∃ tx', Steps (app t tx) tx' ∧ RRep L (v ++ x) tx' := by
  rw [← stripR?_actS hs x]; exact eval_noF L hr (stripR?_hasF hs) hx

theorem direct_step0 (L : Laws) {w p s : List RAtom} {tw : Term}
    (hw : RRep L w tw) (hsp : splitLastF w = some (p, s)) :
    ∃ tw' v, Plus (app L.f tw) v ∧ Subterm (app L.f tw') v ∧ RRep L (actS s (w ++ [.b])) tw' := by
  obtain ⟨hw_eq, hnf⟩ := splitLastF_spec hsp
  obtain ⟨tx', v1, sv1, hsub1, hr'⟩ := eval_hasF L hw hw_eq hnf (.t hw)
  exact ⟨tx', app v1 tw, (L.lawF tw).trans_steps (sv1.context (fun q => app q tw) Beta.left),
    .left hsub1, hr'⟩

theorem direct_step1 (L : Laws) {w v p s : List RAtom} {tw : Term}
    (hw : RRep L w tw) (hst : stripR? w = some v) (hsp : splitLastF v = some (p, s)) :
    ∃ tw' u, Plus (app L.f tw) u ∧ Subterm (app L.f tw') u ∧ RRep L (actS s (v ++ [.box w])) tw' := by
  obtain ⟨hv_eq, hnf⟩ := splitLastF_spec hsp
  obtain ⟨t1, s1, hr1⟩ := eval_stripR L hw hst (.t hw)
  have hnf_w : hasF (w ++ [.b]) = false := by rw [hasF_append, stripR?_hasF hst]; rfl
  have hact_w : actS (w ++ [.b]) w = v ++ [.box w] := by
    rw [actS_append]; simp only [actS]; exact stripR?_actS hst [.box w]
  have h1eq : v ++ (w ++ [.b]) = p ++ [.f] ++ (s ++ (w ++ [.b])) := by rw [hv_eq]; simp [List.append_assoc]
  have hnf_sw : hasF (s ++ (w ++ [.b])) = false := by rw [hasF_append, hnf, hnf_w]; rfl
  obtain ⟨tx', u, su, hsub, hr'⟩ := eval_hasF L hr1 h1eq hnf_sw hw
  rw [actS_append, hact_w] at hr'
  exact ⟨tx', u, (L.lawF tw).trans_steps ((s1.context (fun q => app q tw) Beta.left).trans su), hsub, hr'⟩

-- Abstract projected machine & small grammar of Note 45 (lines 21-66).
inductive PAct where
  | id
  | b
  | p (i : Nat) (g : PAct)
  | seq (a b : PAct)

def pProd (i : Nat) (g : PAct) : Nat × PAct → Nat × PAct
  | (m, h) => if m ≤ i then (m, h) else (i, .seq g (.p (m - i - 1) h))

def pApply : PAct → Nat × PAct → Nat × PAct
  | .id, x => x
  | .b, (m, h) => (m + 1, h)
  | .p i g, x => pProd i g x
  | .seq a b0, x => pApply a (pApply b0 x)

def PEquiv (a b0 : PAct) : Prop := ∀ x, pApply a x = pApply b0 x

theorem pEquiv_refl (a : PAct) : PEquiv a a := fun _ => rfl
theorem pEquiv_trans {a b0 c : PAct} (h1 : PEquiv a b0) (h2 : PEquiv b0 c) : PEquiv a c :=
  fun x => (h1 x).trans (h2 x)
theorem pEquiv_seq {a1 a2 b1 b2 : PAct} (h1 : PEquiv a1 a2) (h2 : PEquiv b1 b2) :
    PEquiv (.seq a1 b1) (.seq a2 b2) := fun x => by simp only [pApply, h2 x]; exact h1 (pApply b2 x)

theorem pProd_pProd {i j : Nat} (hle : j ≤ i) (g h : PAct) :
    PEquiv (.seq (.p i g) (.p j h)) (.p j h) := by
  intro ⟨m, k⟩; simp only [pApply, pProd]
  split
  · rename_i hm; simp [show m ≤ i by omega]
  · simp

theorem pProd_b (g : PAct) : PEquiv (.seq (.p 1 g) .b) (.seq .b (.p 0 g)) := by
  intro ⟨m, h⟩; cases m <;> simp [pApply, pProd]

def isD (d : PAct) : Prop :=
  ∃ g, (PEquiv g .id ∨ ∃ q, PEquiv g (.p 1 q)) ∧ PEquiv d (.seq .b (.seq (.p 0 g) .b))

inductive Safe : PAct → Prop where
  | equiv {a b0 : PAct} : PEquiv a b0 → Safe a → Safe b0
  | dp1d {d1 d2 : PAct} : isD d1 → isD d2 → Safe (.seq d1 (.p 1 d2))
  | l {t : PAct} : Safe t → Safe (.p 0 t)
  | dl {d t : PAct} : isD d → Safe t → Safe (.seq d (.p 0 t))
  | tb {t : PAct} : Safe t → Safe (.seq t .b)
  | tp {t s : PAct} (i : Nat) : Safe t → Safe s → Safe (.seq t (.p i s))

theorem isD_apply {d : PAct} (hd : isD d) {j : Nat} (hj : j ≤ 1) (h : PAct) :
    ∃ r, pApply d (j, h) = (1, r) ∧ PEquiv r (.p j h) := by
  obtain ⟨g, hg, hdeq⟩ := hd
  refine ⟨.seq g (.p j h), ?_, ?_⟩
  · rw [hdeq]; simp [pApply, pProd]
  · rcases hg with hgid | ⟨q, hgq⟩
    · exact pEquiv_trans (pEquiv_seq hgid (pEquiv_refl _)) (fun _ => rfl)
    · exact pEquiv_trans (pEquiv_seq hgq (pEquiv_refl _)) (pProd_pProd hj q h)

theorem Safe.step_apply {f : PAct} (hf : Safe f) :
    ∀ {m : Nat} {h : PAct}, Safe h →
      (let res := pApply f (m, h); (res.1 ≤ 1 ∧ Safe res.2) ∨ ∃ q, res.1 = 1 ∧ PEquiv res.2 (.p 1 q)) := by
  induction hf with
  | equiv heq _ ih => intro m h hh; rw [← heq (m, h)]; exact ih hh
  | @dp1d d1 d2 hd1 _ =>
    intro m h hh
    cases m with
    | zero =>
      obtain ⟨r, hr, hreq⟩ := isD_apply hd1 (j := 0) (by omega) h
      left; simp only [pApply, pProd, Nat.zero_le, ite_true]
      rw [hr]; exact ⟨by omega, .equiv (fun x => (hreq x).symm) (.l hh)⟩
    | succ m' =>
      right; simp only [pApply, pProd]
      split
      · obtain ⟨r, hr, hreq⟩ := isD_apply hd1 (j := 1) (Nat.le_refl 1) h
        have hm1 : m' + 1 = 1 := by omega
        rw [hm1, hr]; exact ⟨h, rfl, hreq⟩
      · let q := PAct.seq d2 (.p (m' + 1 - 1 - 1) h)
        obtain ⟨r, hr, hreq⟩ := isD_apply hd1 (j := 1) (Nat.le_refl 1) q
        rw [hr]; exact ⟨q, rfl, hreq⟩
  | l ht =>
    intro m h hh; left; cases m with
    | zero => simp [pApply, pProd, hh]
    | succ m' => simp only [pApply, pProd, show ¬ m' + 1 ≤ 0 by omega, ite_false]; exact ⟨by omega, .tp m' ht hh⟩
  | @dl d t hd ht _ =>
    intro m h hh; left
    have h0 : (pApply (.p 0 t) (m, h)).1 = 0 ∧ Safe (pApply (.p 0 t) (m, h)).2 := by
      cases m with | zero => simp [pApply, pProd, hh] | succ m' => simp [pApply, pProd]; exact .tp m' ht hh
    show (pApply d (pApply (.p 0 t) (m, h))).1 ≤ 1 ∧ Safe (pApply d (pApply (.p 0 t) (m, h))).2
    rw [show pApply (.p 0 t) (m, h) = (0, (pApply (.p 0 t) (m, h)).2) from Prod.ext h0.1 rfl]
    obtain ⟨r, hr, hreq⟩ := isD_apply hd (j := 0) (by omega) (pApply (.p 0 t) (m, h)).2
    rw [hr]; exact ⟨by omega, .equiv (fun x => (hreq x).symm) (.l h0.2)⟩
  | tb _ ih => intro m h hh; exact ih hh
  | tp i _ hs ih =>
    intro m h hh; simp only [pApply, pProd]
    split
    · exact ih hh
    · exact ih (.tp (m - i - 1) hs hh)

mutual
  inductive HasAct : List RAtom → PAct → Prop where
    | equiv {s : List RAtom} {a b0 : PAct} : PEquiv a b0 → HasAct s a → HasAct s b0
    | nil : HasAct [] .id
    | b {s : List RAtom} {a : PAct} : HasAct s a → HasAct (.b :: s) (.seq .b a)
    | boxes {w v s : List RAtom} {i : Nat} {g a : PAct} :
        stripR? w = some v → HasProj v i g → HasAct s a → HasAct (w ++ s) (.seq (.p i g) a)

  inductive HasProj : List RAtom → Nat → PAct → Prop where
    | zero {w p s : List RAtom} {a : PAct} :
        splitLastF w = some (p, s) → HasAct s a → HasProj w 0 a
    | succ {w v : List RAtom} {n : Nat} {a : PAct} :
        stripR? w = some v → HasProj v n a → HasProj w (n + 1) a
end

theorem HasAct.append {s1 s2 : List RAtom} {a1 a2 : PAct}
    (h1 : HasAct s1 a1) (h2 : HasAct s2 a2) : HasAct (s1 ++ s2) (.seq a1 a2) := by
  match h1 with
  | .equiv heq h' => exact .equiv (pEquiv_seq heq (pEquiv_refl a2)) (HasAct.append h' h2)
  | .nil => exact .equiv (a := a2) (b0 := .seq .id a2) (fun _ => rfl) h2
  | @HasAct.b _ a' h' => exact .equiv (a := .seq .b (.seq a' a2)) (b0 := .seq (.seq .b a') a2) (fun _ => rfl) (.b (HasAct.append h' h2))
  | @HasAct.boxes _ _ _ i g a' hst hu h' =>
    rw [List.append_assoc]
    exact .equiv (a := .seq (.p i g) (.seq a' a2)) (b0 := .seq (.seq (.p i g) a') a2) (fun _ => rfl) (.boxes hst hu (HasAct.append h' h2))

theorem stripR?_append {w1 w2 v1 v2 : List RAtom}
    (h1 : stripR? w1 = some v1) (h2 : stripR? w2 = some v2) :
    stripR? (w1 ++ w2) = some (v1 ++ v2) := by
  induction w1 generalizing v1 with
  | nil => cases h1
  | cons a w1 ih =>
    cases a with
    | f => cases h1 | b => cases h1
    | box u =>
      cases w1 with
      | nil =>
        simp only [stripR?, Option.some.injEq] at h1; subst h1
        cases w2 with | nil => cases h2 | cons a2 w2' => simp [stripR?, h2]
      | cons a1 w1' =>
        simp only [stripR?] at h1
        cases hs : stripR? (a1 :: w1') with
        | none => simp [hs] at h1
        | some v1' =>
          simp only [hs, Option.some.injEq] at h1; subst h1
          have hrec := ih hs
          simp only [List.cons_append] at hrec
          simp only [List.cons_append, stripR?]; rw [hrec]; simp [List.append_assoc]

theorem splitLastF_append_some {u x p s : List RAtom} (hx : splitLastF x = some (p, s)) :
    splitLastF (u ++ x) = some (u ++ p, s) := by
  induction u with | nil => exact hx | cons _ _ ih => simp [splitLastF, ih]

theorem splitLastF_append_none {u x p s : List RAtom}
    (hu : splitLastF u = some (p, s)) (hx : splitLastF x = none) :
    splitLastF (u ++ x) = some (p, s ++ x) := by
  induction u generalizing p s with
  | nil => cases hu
  | cons a u ih =>
    simp only [splitLastF] at hu
    cases h1 : splitLastF u with
    | some ps =>
      simp only [h1, Option.some.injEq, Prod.mk.injEq] at hu; obtain ⟨rfl, rfl⟩ := hu
      simp [splitLastF, ih h1]
    | none =>
      simp only [h1] at hu
      cases a with
      | f =>
        simp only [Option.some.injEq, Prod.mk.injEq] at hu; obtain ⟨rfl, rfl⟩ := hu
        have hnone : splitLastF (u ++ x) = none := by
          have aux : ∀ l, splitLastF l = none → splitLastF (l ++ x) = none := by
            intro l hl
            induction l with
            | nil => exact hx
            | cons c l' ihl =>
              simp only [splitLastF] at hl
              cases h2 : splitLastF l' with
              | some _ => simp [h2] at hl
              | none => simp only [h2] at hl; cases c with | f => cases hl | _ => simp [splitLastF, ihl h2]
          exact aux u h1
        simp [splitLastF, hnone]
      | _ => cases hu

theorem stripR?_noLastF {w v : List RAtom} (h : stripR? w = some v) : splitLastF w = none := by
  induction w generalizing v with
  | nil => cases h
  | cons a w ih =>
    cases a with
    | f => cases h | b => cases h
    | box _ =>
      cases w with
      | nil => rfl
      | cons a1 w1 =>
        simp only [stripR?] at h
        cases h1 : stripR? (a1 :: w1) with
        | none => simp [h1] at h
        | some v' => have hrec := ih h1; unfold splitLastF; rw [hrec]

theorem HasProj_append {u x : List RAtom} {i m : Nat} {g h : PAct}
    (hu : HasProj u i g) (hx : HasProj x m h) :
    HasProj (u ++ x) (pProd i g (m, h)).1 (pProd i g (m, h)).2 := by
  induction i generalizing u x m with
  | zero =>
    cases hu with | zero hspu hasu =>
    cases hx with
    | zero hspx hasx => simp only [pProd, Nat.le_refl, ite_true]; exact .zero (splitLastF_append_some hspx) hasx
    | @succ _ vx m' _ hstx hpx =>
      simp only [pProd, show ¬ m' + 1 ≤ 0 by omega, ite_false, show m' + 1 - 0 - 1 = m' by omega]
      have hbox : HasAct (x ++ []) (.seq (.p m' h) .id) := .boxes hstx hpx .nil
      rw [List.append_nil] at hbox
      exact .zero (splitLastF_append_none hspu (stripR?_noLastF hstx))
        (hasu.append (.equiv (a := .seq (.p m' h) .id) (b0 := .p m' h) (fun _ => rfl) hbox))
  | succ i ih =>
    cases hu with | succ hstu hpu =>
    cases hx with
    | zero hspx hasx => simp only [pProd, Nat.zero_le, ite_true]; exact .zero (splitLastF_append_some hspx) hasx
    | @succ _ vx m' _ hstx hpx =>
      have hrec := ih hpu hpx
      have hst := stripR?_append hstu hstx
      by_cases hle : m' ≤ i
      · simp only [pProd, hle, ite_true] at hrec
        simp only [pProd, show m' + 1 ≤ i + 1 by omega, ite_true]
        exact .succ hst hrec
      · simp only [pProd, hle, ite_false] at hrec
        simp only [pProd, show ¬ m' + 1 ≤ i + 1 by omega, ite_false,
          show m' + 1 - (i + 1) - 1 = m' - i - 1 by omega]
        exact .succ hst hrec

theorem HasAct_actS {s x : List RAtom} {a h : PAct} {m : Nat}
    (hs : HasAct s a) (hx : HasProj x m h) :
    HasProj (actS s x) (pApply a (m, h)).1 (pApply a (m, h)).2 := by
  match hs with
  | .equiv heq h' => rw [← heq (m, h)]; exact HasAct_actS h' hx
  | .nil => exact hx
  | .b h' => exact .succ rfl (HasAct_actS h' hx)
  | .boxes hst hv h' =>
    rw [actS_append, stripR?_actS hst]; exact HasProj_append hv (HasAct_actS h' hx)

theorem HasProj_step0 (L : Laws) {w : List RAtom} {a : PAct} {tw : Term}
    (hw : RRep L w tw) (hp : HasProj w 0 a) :
    let res := pApply a (0, .seq a .b)
    ∃ w' tw' v, Plus (app L.f tw) v ∧ Subterm (app L.f tw') v ∧
      RRep L w' tw' ∧ HasProj w' res.1 res.2 := by
  cases hp with | zero hsp ha =>
  obtain ⟨tw', v, hp', hsub, hr'⟩ := direct_step0 L hw hsp
  have hb1 : HasAct [.b] .b := .equiv (a := .seq .b .id) (b0 := .b) (fun _ => rfl) (.b .nil)
  have hwb : HasProj (w ++ [.b]) 0 (.seq a .b) :=
    .zero (splitLastF_append_none hsp rfl) (ha.append hb1)
  exact ⟨actS _ (w ++ [.b]), tw', v, hp', hsub, hr', HasAct_actS ha hwb⟩

theorem HasProj_step1 (L : Laws) {w : List RAtom} {a : PAct} {tw : Term}
    (hw : RRep L w tw) (hp : HasProj w 1 a) :
    let res := pApply a (0, .seq a (.p 1 a))
    ∃ w' tw' v, Plus (app L.f tw) v ∧ Subterm (app L.f tw') v ∧
      RRep L w' tw' ∧ HasProj w' res.1 res.2 := by
  cases hp with | succ hst hp0 =>
  cases hp0 with | zero hsp ha =>
  obtain ⟨tw', u, hp', hsub, hr'⟩ := direct_step1 L hw hst hsp
  have hbox : HasAct ([.box w] ++ []) (.seq (.p 1 a) .id) :=
    .boxes (w := [.box w]) (v := w) (s := []) rfl (.succ hst (.zero hsp ha)) .nil
  rw [List.append_nil] at hbox
  have hv_box : HasProj (_ ++ [.box w]) 0 (.seq a (.p 1 a)) :=
    .zero (splitLastF_append_none hsp rfl)
      (ha.append (.equiv (a := .seq (.p 1 a) .id) (b0 := .p 1 a) (fun _ => rfl) hbox))
  exact ⟨actS _ (_ ++ [.box w]), tw', u, hp', hsub, hr', HasAct_actS ha hv_box⟩

inductive GoodState : Nat → PAct → Prop where
  | safe {n : Nat} {f : PAct} : n ≤ 1 → Safe f → GoodState n f
  | esc {f q : PAct} : PEquiv f (.p 1 q) → GoodState 1 f
  | r0 {f g : PAct} : (PEquiv g .id ∨ ∃ q, PEquiv g (.p 1 q)) → PEquiv f (.p 1 g) → GoodState 0 f
  | r1 {f g : PAct} : (PEquiv g .id ∨ ∃ q, PEquiv g (.p 1 q)) → PEquiv f (.seq .b (.p 0 g)) → GoodState 0 f
  | r2 {f d : PAct} : isD d → PEquiv f d → GoodState 1 f

theorem GoodState_step (L : Laws) {w : List RAtom} {n : Nat} {a : PAct} {tw : Term}
    (hw : RRep L w tw) (hp : HasProj w n a) (hg : GoodState n a) :
    ∃ w' n' a' tw' v, Plus (app L.f tw) v ∧ Subterm (app L.f tw') v ∧
      RRep L w' tw' ∧ HasProj w' n' a' ∧ GoodState n' a' := by
  cases hg with
  | safe hle hsf =>
    cases n with
    | zero =>
      obtain ⟨w', tw', v, hp', hsub, hr', hpr'⟩ := HasProj_step0 L hw hp
      rcases hsf.step_apply (.tb hsf) (m := 0) with ⟨hle', hsf'⟩ | ⟨q, h1, hq⟩
      · exact ⟨w', _, _, tw', v, hp', hsub, hr', hpr', .safe hle' hsf'⟩
      · rw [h1] at hpr'; exact ⟨w', 1, _, tw', v, hp', hsub, hr', hpr', .esc hq⟩
    | succ n' =>
      have hn0 : n' = 0 := by omega
      subst hn0
      obtain ⟨w', tw', v, hp', hsub, hr', hpr'⟩ := HasProj_step1 L hw hp
      rcases hsf.step_apply (.tp 1 hsf hsf) (m := 0) with ⟨hle', hsf'⟩ | ⟨q, h1, hq⟩
      · exact ⟨w', _, _, tw', v, hp', hsub, hr', hpr', .safe hle' hsf'⟩
      · rw [h1] at hpr'; exact ⟨w', 1, _, tw', v, hp', hsub, hr', hpr', .esc hq⟩
  | @esc _ q hfq =>
    obtain ⟨w', tw', v, hp', hsub, hr', hpr'⟩ := HasProj_step1 L hw hp
    have hres : pApply a (0, .seq a (.p 1 a)) = (0, .seq a (.p 1 a)) := by rw [hfq]; rfl
    have heq : PEquiv (.seq a (.p 1 a)) (.p 1 a) := by
      intro ⟨m, h⟩; simp only [pApply, pProd]
      cases m with
      | zero => rw [hfq]; rfl
      | succ m' =>
        cases m' with
        | zero => rw [hfq]; rfl
        | succ m'' =>
          simp only [show ¬ m'' + 1 + 1 ≤ 1 by omega, ite_false]
          rw [hfq]; rfl
    rw [hres] at hpr'
    exact ⟨w', 0, _, tw', v, hp', hsub, hr', hpr', .r0 (.inr ⟨q, hfq⟩) heq⟩
  | @r0 _ g hg hfg =>
    obtain ⟨w', tw', v, hp', hsub, hr', hpr'⟩ := HasProj_step0 L hw hp
    have hres : pApply a (0, .seq a .b) = (0, .seq a .b) := by rw [hfg]; rfl
    rw [hres] at hpr'
    exact ⟨w', 0, _, tw', v, hp', hsub, hr', hpr', .r1 hg (pEquiv_trans (pEquiv_seq hfg (pEquiv_refl .b)) (pProd_b g))⟩
  | @r1 _ g hg hfg =>
    obtain ⟨w', tw', v, hp', hsub, hr', hpr'⟩ := HasProj_step0 L hw hp
    have hres : pApply a (0, .seq a .b) = (1, .seq a .b) := by rw [hfg]; simp [pApply, pProd]
    rw [hres] at hpr'
    exact ⟨w', 1, _, tw', v, hp', hsub, hr', hpr',
      .r2 ⟨g, hg, pEquiv_trans (pEquiv_seq hfg (pEquiv_refl .b)) (fun _ => rfl)⟩ (pEquiv_refl _)⟩
  | @r2 _ d hd hfd =>
    obtain ⟨w', tw', v, hp', hsub, hr', hpr'⟩ := HasProj_step1 L hw hp
    have hd' : isD a := by obtain ⟨g, hg, hde⟩ := hd; exact ⟨g, hg, pEquiv_trans hfd hde⟩
    obtain ⟨r, hr, hreq⟩ := isD_apply hd' (j := 0) (by omega) (.seq a (.p 1 a))
    rw [hr] at hpr'
    exact ⟨w', 1, r, tw', v, hp', hsub, hr', hpr', .safe (Nat.le_refl 1) (.equiv (fun x => (hreq x).symm) (.l (.dp1d hd' hd')))⟩

inductive RTree where
  | f
  | t (a : RTree)
  | box (a : RTree)
  | comp (a b : RTree)

def RTree.word : RTree → List RAtom
  | .f => [.f]
  | .t a => a.word ++ [.b]
  | .box a => [.box a.word]
  | .comp a b => a.word ++ b.word

def RTree.term (L : Laws) : RTree → Term
  | .f => L.f
  | .t a => T L (a.term L)
  | .box a => Ccomb (a.term L)
  | .comp a b => comp2 (a.term L) (b.term L)

theorem RTree.rep (L : Laws) (r : RTree) : RRep L r.word (r.term L) := by
  induction r with | f => exact .f | t _ ih => exact .t ih | box _ ih => exact .box ih | comp _ _ ih1 ih2 => exact .comp ih1 ih2

inductive EntryRes where | val (r : RTree) | hit (r : RTree) | fail

def isSeedWord (w : List RAtom) : Bool :=
  match w.reverse with
  | .box (.box z :: []) :: .f :: _ => match z.reverse with | .f :: _ => true | _ => false
  | _ => false

theorem isSeedWord_proj {w : List RAtom} (h : isSeedWord w = true) : HasProj w 0 (.p 1 .id) := by
  unfold isSeedWord at h
  cases hr : w.reverse with
  | nil => simp [hr] at h
  | cons a rest =>
    cases a with
    | f => simp [hr] at h | b => simp [hr] at h
    | box inner =>
      cases inner with
      | nil => simp [hr] at h
      | cons a1 tail =>
        cases a1 with
        | f => simp [hr] at h | b => simp [hr] at h
        | box z =>
          cases tail with
          | cons _ _ => simp [hr] at h
          | nil =>
            cases rest with
            | nil => simp [hr] at h
            | cons b0 rest' =>
              cases b0 with
              | b => simp [hr] at h | box _ => simp [hr] at h
              | f =>
                cases hz : z.reverse with
                | nil => simp [hr, hz] at h
                | cons c zrest =>
                  cases c with
                  | b => simp [hr, hz] at h | box _ => simp [hr, hz] at h
                  | f =>
                    have hw : w = (rest'.reverse ++ [.f]) ++ [.box [.box z]] := by
                      have h1 := congrArg List.reverse hr
                      simp only [List.reverse_reverse, List.reverse_cons] at h1; simpa [List.append_assoc] using h1
                    have hz' : z = zrest.reverse ++ [.f] := by
                      have h1 := congrArg List.reverse hz
                      simp only [List.reverse_reverse, List.reverse_cons] at h1; exact h1
                    have hspz : splitLastF z = some (zrest.reverse, []) := by
                      rw [hz']; simpa using splitLastF_append_some (u := zrest.reverse) (x := [RAtom.f]) (p := []) (s := []) rfl
                    have hspw : splitLastF w = some (rest'.reverse, [.box [.box z]]) := by
                      rw [hw]
                      have h1 : splitLastF (rest'.reverse ++ [RAtom.f]) = some (rest'.reverse, []) := by
                        simpa using splitLastF_append_some (u := rest'.reverse) (x := [RAtom.f]) (p := []) (s := []) rfl
                      exact splitLastF_append_none h1 (x := [.box [.box z]]) rfl
                    have hbox : HasAct ([.box [.box z]] ++ []) (.seq (.p 1 .id) .id) :=
                      .boxes (w := [.box [.box z]]) (v := [.box z]) (s := []) rfl (.succ rfl (.zero hspz .nil)) .nil
                    rw [List.append_nil] at hbox
                    exact .zero hspw (.equiv (a := .seq (.p 1 .id) .id) (b0 := .p 1 .id) (fun _ => rfl) hbox)

def evalEntry : Nat → RTree → RTree → EntryRes
  | 0, _, _ => .fail
  | fuel + 1, .f, x =>
    if isSeedWord x.word then .hit x
    else match evalEntry fuel x (.t x) with
    | .hit r => .hit r
    | .fail => .fail
    | .val y => evalEntry fuel y x
  | fuel + 1, .t a, x => evalEntry fuel a (.box x)
  | _ + 1, .box a, x => .val (.comp a x)
  | fuel + 1, .comp a b, x =>
    match evalEntry fuel b x with
    | .hit r => .hit r
    | .fail => .fail
    | .val y => evalEntry fuel a y

def EntryOk (L : Laws) (w x : RTree) : EntryRes → Prop
  | .val r => Steps (app (w.term L) (x.term L)) (r.term L)
  | .hit r => isSeedWord r.word = true ∧ ∃ v, Steps (app (w.term L) (x.term L)) v ∧ Subterm (app L.f (r.term L)) v
  | .fail => True

theorem evalEntry_sound (L : Laws) : ∀ (fuel : Nat) (w x : RTree), EntryOk L w x (evalEntry fuel w x)
  | 0, _, _ => trivial
  | fuel + 1, .f, x => by
    simp only [evalEntry]
    split
    · rename_i hs; exact ⟨hs, app L.f (x.term L), .refl, .here⟩
    · have ih1 := evalEntry_sound L fuel x (.t x)
      cases h1 : evalEntry fuel x (.t x) with
      | fail => simp only [EntryOk]
      | hit r =>
        rw [h1] at ih1; obtain ⟨hs, v, sv, hsub⟩ := ih1
        exact ⟨hs, app v (x.term L), (plus_steps (L.lawF (x.term L))).trans (sv.context (fun q => app q _) Beta.left), .left hsub⟩
      | val y =>
        rw [h1] at ih1
        have ih2 := evalEntry_sound L fuel y x
        cases h2 : evalEntry fuel y x with
        | fail => simp only [h2, EntryOk]
        | hit r =>
          rw [h2] at ih2; simp only [h2, EntryOk]; obtain ⟨hs, v, sv, hsub⟩ := ih2
          exact ⟨hs, v, ((plus_steps (L.lawF (x.term L))).trans (ih1.context (fun q => app q _) Beta.left)).trans sv, hsub⟩
        | val z =>
          rw [h2] at ih2; simp only [h2, EntryOk]
          exact ((plus_steps (L.lawF (x.term L))).trans (ih1.context (fun q => app q _) Beta.left)).trans ih2
  | fuel + 1, .t a, x => by
    simp only [evalEntry]
    have ih := evalEntry_sound L fuel a (.box x)
    cases h1 : evalEntry fuel a (.box x) with
    | fail => simp only [EntryOk]
    | hit r => rw [h1] at ih; obtain ⟨hs, v, sv, hsub⟩ := ih; exact ⟨hs, v, (plus_steps (L.lawT _ _)).trans sv, hsub⟩
    | val y => rw [h1] at ih; exact (plus_steps (L.lawT _ _)).trans ih
  | _ + 1, .box a, x => Steps.next (Ccomb_step (a.term L) (x.term L)) .refl
  | fuel + 1, .comp a b, x => by
    simp only [evalEntry]
    have ih1 := evalEntry_sound L fuel b x
    cases h1 : evalEntry fuel b x with
    | fail => simp only [EntryOk]
    | hit r =>
      rw [h1] at ih1; obtain ⟨hs, v, sv, hsub⟩ := ih1
      exact ⟨hs, app (a.term L) v, Steps.next (comp2_step _ _ _) (sv.context (fun q => app _ q) Beta.right), .right hsub⟩
    | val y =>
      rw [h1] at ih1
      have ih2 := evalEntry_sound L fuel a y
      cases h2 : evalEntry fuel a y with
      | fail => simp only [h2, EntryOk]
      | hit r =>
        rw [h2] at ih2; simp only [h2, EntryOk]; obtain ⟨hs, v, sv, hsub⟩ := ih2
        exact ⟨hs, v, (Steps.next (comp2_step _ _ _) (ih1.context (fun q => app _ q) Beta.right)).trans sv, hsub⟩
      | val z =>
        rw [h2] at ih2; simp only [h2, EntryOk]
        exact (Steps.next (comp2_step _ _ _) (ih1.context (fun q => app _ q) Beta.right)).trans ih2

def isHitRes : EntryRes → Bool | .hit _ => true | _ => false
theorem evalEntry_hits : isHitRes (evalEntry 80 .f .f) = true := by decide

theorem noSN_ff_rs (L : Laws) : ¬ SN (app L.f L.f) := by
  have hok := evalEntry_hits
  have hs := evalEntry_sound L 80 .f .f
  cases he : evalEntry 80 .f .f with
  | fail => simp [he, isHitRes] at hok
  | val _ => simp [he, isHitRes] at hok
  | hit r =>
    rw [he] at hs
    obtain ⟨hseed, v, sv, hsub⟩ := hs
    let S := { s : List RAtom × Nat × PAct × Term // RRep L s.1 s.2.2.2 ∧ HasProj s.1 s.2.1 s.2.2.1 ∧ GoodState s.2.1 s.2.2.1 }
    have hno : ¬ SN (app L.f (r.term L)) :=
      SN.no_chain (α := S) (fun s => app L.f s.1.2.2.2)
        (fun ⟨⟨_, _, _, _⟩, hrep, hpr, hgd⟩ => by
          obtain ⟨w', n', a', tw', u, hp, hsub', hrep', hpr', hgd'⟩ := GoodState_step L hrep hpr hgd
          exact ⟨⟨(w', n', a', tw'), hrep', hpr', hgd'⟩, u, hp, hsub'⟩)
        ⟨(r.word, 0, .p 1 .id, r.term L), r.rep L, isSeedWord_proj hseed, .r0 (.inl (pEquiv_refl _)) (pEquiv_refl _)⟩
    intro hsn; exact hno ((hsn.steps sv).subterm hsub)

def parseSitePath (s : String) : Option Path :=
  if s == "-" then some []
  else s.toList.mapM (fun c => match c with | '0' => some false | '1' => some true | _ => none)

def verifyRS (t : Term) (cut : Nat) (site : Path) (outer inner : Nat) : Bool :=
  if outer == 0 || inner == 0 || cut > 32 || outer > 32 || inner > 32 || !isLambdaI t then false
  else match walkHead cut t with
  | none => false
  | some u => match selectSub u site with
    | some ⟨app f f', _⟩ =>
      if f == f' && closed 0 f then
        match walkHead outer (app f (var 0)) with
        | some (app (app (var 0) t0) (var 0)) =>
          if closed 1 t0 then
            walkHead inner (app t0 (var 1)) ==
              some (app (var 0) (lam (lam (app (var 3) (app (var 1) (var 0))))))
          else false
        | _ => false
      else false
    | _ => false

theorem verifyRS_sound {t : Term} {cut : Nat} {site : Path} {outer inner : Nat}
    (h : verifyRS t cut site outer inner = true) : ¬ HasNormalForm t := by
  unfold verifyRS at h
  split at h; · cases h
  rename_i hbounds
  have houtPos : 0 < outer := by cases outer with | zero => simp at hbounds | succ _ => exact Nat.zero_lt_succ _
  have hinPos : 0 < inner := by cases inner with | zero => simp at hbounds | succ _ => exact Nat.zero_lt_succ _
  have hli : isLambdaI t = true := by cases h1 : isLambdaI t with | false => simp [h1] at hbounds | true => rfl
  cases hcut : walkHead cut t with
  | none => simp [hcut] at h
  | some u =>
    simp only [hcut] at h
    cases hsel : selectSub u site with
    | none => simp [hsel] at h
    | some sub =>
      rcases sub with ⟨s0, hsub⟩; simp only [hsel] at h
      cases s0 with
      | var _ => simp at h | lam _ => simp at h
      | app f f' =>
        simp only [] at h
        split at h
        · rename_i hfc
          simp only [Bool.and_eq_true, beq_iff_eq] at hfc; obtain ⟨rfl, hfcl⟩ := hfc
          cases hout : walkHead outer (app f (var 0)) with
          | none => simp [hout] at h
          | some v =>
            simp only [hout] at h
            cases v with
            | var _ => simp at h | lam _ => simp at h
            | app v1 v2 =>
              cases v1 with
              | var _ => simp at h | lam _ => simp at h
              | app x0t t0 =>
                cases x0t with
                | lam _ => simp at h | app _ _ => simp at h
                | var i0 =>
                  cases i0 with
                  | succ _ => simp at h
                  | zero =>
                    cases v2 with
                    | lam _ => simp at h | app _ _ => simp at h
                    | var j0 =>
                      cases j0 with
                      | succ _ => simp at h
                      | zero =>
                        simp only [] at h
                        split at h
                        · rename_i ht0
                          have hin : walkHead inner (app t0 (var 1)) =
                              some (app (var 0) (lam (lam (app (var 3) (app (var 1) (var 0)))))) := by
                            simpa [beq_iff_eq] using h
                          let L : Laws := {
                            f := f, t0 := t0, hf := hfcl, ht0 := ht0
                            lawF := fun x => by
                              have s := headPlus_subst (walkHead_plus houtPos hout) 0 x
                              simp only [subst, Nat.lt_irrefl, ite_false, ite_true,
                                closed_subst (Nat.le_refl 0) hfcl] at s
                              obtain ⟨w, hw, sw⟩ := s; exact (Plus.single hw.beta).trans_steps sw
                            lawT := fun x y => by
                              have s := headPlus_subst (headPlus_subst (walkHead_plus hinPos hin)
                                1 (lift0 1 y)) 0 x
                              simp only [subst, Nat.lt_irrefl, ite_false, ite_true,
                                show 0 < 1 by omega, show 0 < 2 by omega, show 1 < 2 by omega,
                                show 0 < 3 by omega, show 1 < 3 by omega,
                                closed_subst (Nat.le_refl 1) ht0] at s
                              have hy : subst 0 x (lift0 1 y) = y := subst_lift0 0 _ y
                              have hcy : subst 2 (lift 0 (lift 0 x)) (lift 0 (lift 0 (lift0 1 y))) = lift0 2 y := by
                                rw [← lift_sub_lo (lift 0 (lift0 1 y)) (lift 0 x) (Nat.zero_le 1),
                                  ← lift_sub_lo (lift0 1 y) x (Nat.zero_le 0), subst_lift0 0 _ y]; rfl
                              rw [hy, hcy] at s
                              obtain ⟨w, hw, sw⟩ := s; exact (Plus.single hw.beta).trans_steps sw
                          }
                          exact lambdaI_subterm_wrap_div hli (walkHead_steps hcut) hsub (noSN_ff_rs L)
                        · cases h
        · cases h

end RS

end Limb.Theory.WordMachines
