import Recurrence
import Theory.Common

/-!
Size-descent non-termination proof for LID 38700297.
A function `X` demands its first argument `t` through `F t` and all remaining
arguments directly. This invariant is preserved when stepping from `X` to
`G (G X) (X (K z))`, while strictly decreasing the putative normal-form size.
-/
namespace Limb.Theory.Demand
open Limb.Trap Limb.Trap.Term Limb.Recurrence Limb.Theory.Common

def K (x : Term) : Term := lam (lift 0 x)
def D (x y z : Term) : Term := app x (app y (app x (K z)))
def G (x : Term) : Term := lam (lam (D (lift 0 (lift 0 x)) (var 1) (var 0)))
def F : Term := lam (app (var 0) (G (var 0)))
def A : Term := G F
def B : Term := G A
def V : Term := var 0

def Bound (n : Nat) (t : Term) : Prop :=
  ∃ v, Steps t v ∧ Normal v ∧ size v ≤ n

theorem Bound.move (h : Bound n t) (p : Steps t u) : Bound n u := by
  obtain ⟨v, q, nf, le⟩ := h
  obtain ⟨w, r, s⟩ := confluence p q
  obtain rfl := Limb.Recurrence.same s nf
  exact ⟨v, r, nf, le⟩

theorem Bound.part (h : Bound n t) (p : Needs u k t) : Bound n u := by
  obtain ⟨v, q, nf, le⟩ := h
  obtain ⟨w, r, s, e⟩ := project p q nf
  exact ⟨w, r, s, by omega⟩

theorem rename (t : Term) (i : Nat) :
    size (subst i (var i) t) = size t ∧
    Limb.Verify.reducible (subst i (var i) t) = Limb.Verify.reducible t := by
  induction t generalizing i with
  | var j => simp [subst]; split <;> first | exact ⟨rfl, rfl⟩ | split <;> exact ⟨rfl, rfl⟩
  | lam _ ih =>
    simp [subst, lift, size, Limb.Verify.reducible, ih (i + 1)]
  | app f a il ir =>
    have root : Limb.Verify.rootRedex (app (subst i (var i) f) (subst i (var i) a)) =
        Limb.Verify.rootRedex (app f a) := by
      cases f with
      | var j => simp [subst]; split <;> first | rfl | split <;> rfl
      | _ => rfl
    simp [subst, size, Limb.Verify.reducible, root, il i, ir i]

/-- If `t` reaches a lambda, applying it to a free variable preserves normalizability
and strictly decreases the normal-form size bound. -/
theorem Bound.test (h : Bound n t) (p : Steps t (lam b)) :
    ∃ m, m < n ∧ Bound m (app t V) := by
  obtain ⟨v, q, nf, le⟩ := h.move p
  obtain ⟨w, rfl, s⟩ := splitLam q rfl
  have hw : Normal w := by rintro ⟨_, r⟩; exact nf ⟨_, .body r⟩
  have nw : Limb.Verify.reducible w = false := by
    cases e : Limb.Verify.reducible w with
    | false => rfl
    | true => exact False.elim (Limb.Verify.hasBeta e hw)
  refine ⟨size w, le, _, ((p.trans q).context (fun x => app x V) Beta.left).trans
    (.next .root .refl), ?_, ?_⟩
  · exact Limb.Verify.irreducible ((rename w 0).2.trans nw)
  · exact Nat.le_of_eq (rename w 0).1

def chain (f : Term) (xs : List Term) : Term := xs.foldl app f

theorem stepsChain (xs : List Term) (s : Steps t u) :
    Steps (chain t xs) (chain u xs) := by
  induction xs generalizing t u with
  | nil => exact s
  | cons a _ ih => exact ih (s.context (fun x => app x a) Beta.left)

theorem partChain (xs : List Term) (hf : Neutral f) :
    Neutral (chain f xs) ∧ (∀ t, t ∈ xs → ∃ k, Needs t k (chain f xs)) ∧
      ∃ k, Needs f k (chain f xs) := by
  rw [← List.reverse_reverse xs]
  generalize xs.reverse = ys
  induction ys with
  | nil => exact ⟨hf, by simp, 0, .here⟩
  | cons a ys ih =>
    simp only [List.reverse_cons, chain, List.foldl_append, List.foldl_cons, List.foldl_nil]
    refine ⟨.ap ih.1, ?_, ?_⟩
    · intro t h
      simp only [List.mem_append, List.mem_singleton] at h
      rcases h with p | rfl
      · obtain ⟨k, s⟩ := ih.2.1 t p
        exact ⟨_, .funPart ih.1 s⟩
      · exact ⟨_, .arg ih.1 .here⟩
    · obtain ⟨k, s⟩ := ih.2.2
      exact ⟨_, .funPart ih.1 s⟩

theorem one (x : Term) : Steps (app F x) (app x (G x)) := .next .root .refl

theorem two (x y z : Term) : Steps (app (app (G x) y) z) (D x y z) := by
  apply Steps.next (.left .root)
  apply Steps.next .root
  simp [D, K, lift, subst, lift_lift _ (Nat.zero_le 0), sub_lift]
  exact .refl

theorem pop (x y : Term) : Steps (app (K x) y) x := by
  apply Steps.next .root
  rw [sub_lift]
  exact .refl

theorem unwrap (t : Term) : Steps (app F (K t)) t := (one _).trans (pop _ _)

theorem aStep (x y : Term) : Steps (app (app A x) y) (app F (app x y)) :=
  (two F x y).trans (((unwrap y).context (app x) Beta.right).context (app F) Beta.right)

theorem bStep (x t y : Term) :
    Steps (app (app (app B x) t) y) (app F (app (app x (app A (K t))) y)) :=
  ((two A x t).context (fun z => app z y) Beta.left).trans (aStep _ _)

def Demands (X : Term) : Prop :=
  ∀ t xs n, Bound n (chain (app X t) xs) →
    Bound n (app F t) ∧ ∀ x ∈ xs, Bound n x

theorem demandBase (t y : Term) (xs : List Term)
    (h : Bound n (chain (app (app (app B V) t) y) xs)) :
    Bound n (app F t) ∧ ∀ x ∈ y :: xs, Bound n x := by
  let f := app (app V (app A (K t))) y
  have p := h.move (stepsChain xs ((bStep V t y).trans (one _)))
  have hf : Neutral (app f (G f)) := .ap (.ap (.ap .var))
  obtain ⟨_, all, _, back⟩ := partChain xs hf
  have q := p.part back
  constructor
  · have sub : Needs (app A (K t)) 3 (app f (G f)) :=
      .funPart (.ap (.ap .var)) (.funPart (.ap .var) (.arg .var .here))
    obtain ⟨m, lt, r⟩ := (q.part sub).test (.next .root .refl)
    obtain ⟨u, s, e, le⟩ := r.move ((aStep (K t) V).trans ((pop _ _).context (app F) Beta.right))
    exact ⟨u, s, e, by omega⟩
  · intro x hx
    rcases List.mem_cons.mp hx with rfl | hy
    · exact q.part (.funPart (.ap (.ap .var)) (.arg (.ap .var) .here))
    · obtain ⟨k, r⟩ := all x hy
      exact p.part r

theorem weaken (h : Bound m x) (le : m ≤ n) : Bound n x := by
  obtain ⟨v, p, nf, b⟩ := h
  exact ⟨v, p, nf, Nat.le_trans b le⟩

theorem sufficient (h : ∀ t y xs n, Bound n (chain (app (app X t) y) xs) →
      Bound n (app F t) ∧ ∀ x ∈ y :: xs, Bound n x)
    (l : ∀ t, ∃ b, Steps (app X t) (lam b)) : Demands X := by
  intro t xs n p
  cases xs with
  | cons y ys => exact h t y ys n p
  | nil =>
    obtain ⟨_, s⟩ := l t
    obtain ⟨m, lt, r⟩ := Bound.test (t := app X t) p s
    exact ⟨weaken (h t V [] m r).1 (Nat.le_of_lt lt), by simp⟩

theorem start : Demands (app B V) := by
  apply sufficient (fun t y xs _ => demandBase t y xs)
  intro t
  exact ⟨_, (two A V t).trans (.next .root .refl)⟩

def Y (X : Term) : Term := app (G (G X)) (app X (K V))

theorem req (h : Demands X) (p : Bound n (app (G X) (K t))) : Bound n (app F t) := by
  obtain ⟨m, lt, q⟩ := p.test (.next .root .refl)
  have r := q.move ((two X (K t) V).trans ((pop _ _).context (app X) Beta.right))
  exact weaken (h t [] m r).1 (Nat.le_of_lt lt)

theorem advance (h : Demands X) : Demands (Y X) := by
  apply sufficient
  · intro t y xs n p
    let d := app (G X) (K t)
    let e := app X (K y)
    let a := app (app (app X (K V)) d) e
    have s : Steps (app (app (Y X) t) y) (app X a) :=
      ((two (G X) (app X (K V)) t).context (fun z => app z y) Beta.left).trans (two _ _ _)
    obtain ⟨r, g⟩ := h a xs n (p.move (stepsChain xs s))
    have all := (h (K V) [d, e, G a] n (r.move (one _))).2
    have b := all e (by simp)
    exact ⟨req h (all d (by simp)), fun x hx => by
      rcases List.mem_cons.mp hx with rfl | k
      · exact (h (K x) [] n b).1.move (unwrap _)
      · exact g x k⟩
  · intro t
    exact ⟨_, (two (G X) (app X (K V)) t).trans (.next .root .refl)⟩

theorem smaller (h : Demands X) (p : Bound n (app F X)) :
    ∃ m, m < n ∧ Bound m (app F (Y X)) := by
  have q := (h (G X) [] n (p.move (one X))).1.move (one (G X))
  obtain ⟨m, lt, s⟩ := q.test (.next .root .refl)
  have r := s.move (two X (G (G X)) V)
  exact ⟨m, lt, (h (Y X) [] m r).1⟩

theorem impossible (n : Nat) (h : Demands X) (p : Bound n (app F X)) : False := by
  induction n using Nat.strongRecOn generalizing X with
  | ind n ih =>
    obtain ⟨m, lt, r⟩ := smaller h p
    exact ih m lt (advance h) r

theorem lid38700297 : ∃ t, Limb.Verify.decode 38700297 = some t ∧ ¬ HasNormalForm t := by
  refine ⟨app delta F, rfl, ?_⟩
  rintro ⟨v, s, nf⟩
  have p : Bound (size v) (app delta F) := ⟨_, s, nf, Nat.le_refl _⟩
  have q := p.move (.next .root ((one F).trans (one A)))
  obtain ⟨m, _, r⟩ := q.test (.next .root .refl)
  exact impossible m start (r.move (aStep B V))

end Limb.Theory.Demand
