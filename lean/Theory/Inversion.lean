import Verify
import Theory.Common

/-!
Single-step beta-reduction inversion on De Bruijn terms.
Surviving arguments are recovered from the target; erased arguments are supplied
as a finite candidate list `E` in the redex scope. The specification holds for
open terms and defines a reference enumerator without LID search pruning.
-/
namespace Limb.Theory.Inversion
open Limb.Trap Limb.Trap.Term Limb.Verify Limb.Theory.Common

def uses (k : Nat) : Term → Nat
  | var i => if i = k then 1 else 0
  | lam b => uses (k + 1) b
  | app f a => uses k f + uses k a

/-- Either this exact subtree is chosen as a copy of `a`, or we descend into its children. -/
def hit (k : Nat) (a t : Term) : List Term := if t = a then [var k] else []

def bodies (k : Nat) (a : Term) : Term → List Term
  | var i => hit k a (var i) ++ [lift k (var i)]
  | lam b => hit k a (lam b) ++ (bodies (k + 1) (lift 0 a) b).map lam
  | app f x => hit k a (app f x) ++
      (bodies k a f).flatMap fun g => (bodies k a x).map (app g)

private theorem fromHit (h : b ∈ hit k a t) : subst k a b = t := by
  unfold hit at h
  split at h
  · obtain rfl := List.mem_singleton.mp h
    simp [subst, *]
  · contradiction

theorem sound (h : b ∈ bodies k a t) : subst k a b = t := by
  induction t generalizing k a b with
  | var i =>
    rw [bodies, List.mem_append] at h
    rcases h with h | h
    · exact fromHit h
    · obtain rfl := List.mem_singleton.mp h
      exact sub_lift _ _ _
  | lam t ih =>
    rw [bodies, List.mem_append] at h
    rcases h with h | h
    · exact fromHit h
    · obtain ⟨v, hv, rfl⟩ := List.mem_map.mp h
      exact congrArg lam (ih hv)
  | app f x il ir =>
    rw [bodies, List.mem_append] at h
    rcases h with h | h
    · exact fromHit h
    · obtain ⟨g, l, h⟩ := List.mem_flatMap.mp h
      obtain ⟨y, r, rfl⟩ := List.mem_map.mp h
      exact app_eq (il l) (ir r)

theorem complete (b a : Term) (k : Nat) : b ∈ bodies k a (subst k a b) := by
  induction b generalizing k a with
  | var i =>
    rcases Nat.lt_trichotomy i k with l | e | g
    · rw [subst, ite_eq_left l, bodies]
      exact List.mem_append_right _ (List.mem_singleton.mpr (by simp [lift, l]))
    · subst i
      rw [subst, ite_eq_right (by omega), ite_eq_left rfl]
      cases a <;> simp [bodies, hit]
    · rw [subst, ite_eq_right (by omega), ite_eq_right (by omega), bodies]
      exact List.mem_append_right _ (List.mem_singleton.mpr (by
        simp [lift, show ¬ i - 1 < k by omega, show i - 1 + 1 = i by omega]))
  | lam t ih =>
    rw [subst, bodies]
    exact List.mem_append_right _ (List.mem_map.mpr ⟨_, ih _ _, rfl⟩)
  | app f x il ir =>
    rw [subst, bodies]
    exact List.mem_append_right _ (List.mem_flatMap.mpr
      ⟨_, il _ _, List.mem_map.mpr ⟨_, ir _ _, rfl⟩⟩)

theorem bodies_iff : b ∈ bodies k a t ↔ subst k a b = t :=
  ⟨sound, fun e => e ▸ complete _ _ _⟩

/-- Substituting `I` proposes an unlifted argument; checking `lift 0 v = t`
rejects any variable capture, even under nested lambdas. -/
def lower (t : Term) : Option Term :=
  let v := subst 0 I t
  if lift 0 v = t then some v else none

theorem lower_iff : lower t = some a ↔ lift 0 a = t := by
  constructor
  · intro h
    unfold lower at h
    dsimp at h
    split at h
    · obtain rfl := Option.some.inj h
      assumption
    · contradiction
  · rintro rfl
    simp [lower, sub_lift]

def candidates : Term → List Term
  | var i => [var i]
  | lam b => lam b :: (candidates b).filterMap lower
  | app f x => app f x :: (candidates f ++ candidates x)

theorem self_candidate (a : Term) : a ∈ candidates a := by
  cases a <;> simp [candidates]

theorem survives (h : 0 < uses k b) : a ∈ candidates (subst k a b) := by
  induction b generalizing k a with
  | var i =>
    have e : i = k := by
      rw [uses] at h
      split at h <;> first | assumption | omega
    subst i
    simpa [subst] using self_candidate a
  | lam b ih =>
    rw [subst, candidates]
    exact List.mem_cons_of_mem _ (List.mem_filterMap.mpr
      ⟨lift 0 a, ih h, lower_iff.mpr rfl⟩)
  | app f x il ir =>
    rw [uses] at h
    rw [subst, candidates]
    apply List.mem_cons_of_mem
    by_cases q : 0 < uses k f
    · exact List.mem_append_left _ (il q)
    · exact List.mem_append_right _ (ir (by omega))

theorem erase (a t : Term) (k : Nat) : lift k t ∈ bodies k a t :=
  bodies_iff.mpr (sub_lift _ _ _)

/-- Extra list `E` restricts only erasing steps where the argument disappears. -/
def roots (E : List Term) (t : Term) : List Term :=
  ((candidates t ++ E).eraseDups).flatMap fun a =>
    ((bodies 0 a t).filter fun b => decide (0 < uses 0 b ∨ a ∈ E)).map
      (fun b => app (lam b) a)

def sources (E : List Term) : Term → List Term
  | var i => roots E (var i)
  | lam b => roots E (lam b) ++ (sources E b).map lam
  | app f a => roots E (app f a) ++
      ((sources E f).map (fun g => app g a) ++ (sources E a).map (app f))

inductive Allowed (E : List Term) : Term → Term → Prop where
  | root : (0 < uses 0 b ∨ a ∈ E) → Allowed E (app (lam b) a) (subst 0 a b)
  | body : Allowed E b b' → Allowed E (lam b) (lam b')
  | left : Allowed E f f' → Allowed E (app f a) (app f' a)
  | right : Allowed E a a' → Allowed E (app f a) (app f a')

theorem Allowed.beta (h : Allowed E s t) : Beta s t := by
  induction h with
  | root => exact .root
  | body _ ih => exact .body ih
  | left _ ih => exact .left ih
  | right _ ih => exact .right ih

private theorem fromRoot (h : s ∈ roots E t) : Allowed E s t := by
  obtain ⟨a, _, q⟩ := List.mem_flatMap.mp h
  obtain ⟨b, r, rfl⟩ := List.mem_map.mp q
  obtain ⟨hb, ok⟩ := List.mem_filter.mp r
  rw [← sound hb]
  exact .root (of_decide_eq_true ok)

theorem fromSources (h : s ∈ sources E t) : Allowed E s t := by
  induction t generalizing s with
  | var i => exact fromRoot h
  | lam b ih =>
    rw [sources, List.mem_append] at h
    rcases h with l | r
    · exact fromRoot l
    · obtain ⟨u, hu, rfl⟩ := List.mem_map.mp r
      exact .body (ih hu)
  | app f a il ir =>
    rw [sources, List.mem_append, List.mem_append] at h
    rcases h with q | l | r
    · exact fromRoot q
    · obtain ⟨u, hu, rfl⟩ := List.mem_map.mp l
      exact .left (il hu)
    · obtain ⟨u, hu, rfl⟩ := List.mem_map.mp r
      exact .right (ir hu)

theorem Allowed.recover (h : Allowed E s t) : s ∈ sources E t := by
  induction h with
  | @root b a g =>
    have p : app (lam b) a ∈ roots E (subst 0 a b) := by
      unfold roots
      refine List.mem_flatMap.mpr ⟨a, ?_, List.mem_map.mpr ⟨b, ?_, rfl⟩⟩
      · rw [List.mem_eraseDups, List.mem_append]
        exact g.imp_left survives
      · exact List.mem_filter.mpr ⟨complete _ _ _, decide_eq_true g⟩
    generalize subst 0 a b = t at *
    cases t <;> simp [sources, p]
  | body _ ih =>
    rw [sources]
    exact List.mem_append_right _ (List.mem_map.mpr ⟨_, ih, rfl⟩)
  | left _ ih =>
    rw [sources]
    exact List.mem_append_right _ (List.mem_append_left _ (List.mem_map.mpr ⟨_, ih, rfl⟩))
  | right _ ih =>
    rw [sources]
    exact List.mem_append_right _ (List.mem_append_right _ (List.mem_map.mpr ⟨_, ih, rfl⟩))

theorem sources_iff : s ∈ sources E t ↔ Allowed E s t :=
  ⟨fromSources, Allowed.recover⟩

theorem all_steps : Beta s t ↔ ∃ E, s ∈ sources E t := by
  constructor
  · intro h
    induction h with
    | @root b a => exact ⟨[a], Allowed.recover (.root (.inr (by simp)))⟩
    | body _ ih =>
      obtain ⟨E, p⟩ := ih
      exact ⟨E, Allowed.recover (.body (fromSources p))⟩
    | left _ ih =>
      obtain ⟨E, p⟩ := ih
      exact ⟨E, Allowed.recover (.left (fromSources p))⟩
    | right _ ih =>
      obtain ⟨E, p⟩ := ih
      exact ⟨E, Allowed.recover (.right (fromSources p))⟩
  · rintro ⟨E, p⟩
    exact (fromSources p).beta

/-- For an arbitrary goal we allow reducing to a join point before inverting;
for a normal goal inversion alone suffices. -/
inductive Reverse : Term → Term → Prop where
  | refl : Reverse t t
  | step : Reverse t u → s ∈ sources E u → Reverse t s

theorem reverse_iff : Reverse t s ↔ Steps s t := by
  constructor
  · intro h
    induction h with
    | refl => exact .refl
    | step _ p ih => exact .next ((fromSources p).beta) ih
  · intro h
    induction h with
    | refl => exact .refl
    | next p _ ih =>
      obtain ⟨_, q⟩ := all_steps.mp p
      exact .step ih q

def Join (s t : Term) : Prop := ∃ v, Steps s v ∧ Steps t v

theorem encounter : Join s t ↔ ∃ v, Steps t v ∧ Reverse v s := by
  simp only [Join, reverse_iff, and_comm]

theorem Join.trans (h : Join s t) (g : Join t u) : Join s u := by
  obtain ⟨x, p, q⟩ := h
  obtain ⟨y, r, w⟩ := g
  obtain ⟨z, f, a⟩ := confluence q r
  exact ⟨z, p.trans f, w.trans a⟩

private theorem fixedNormal (nf : Normal v) (p : Steps v u) : u = v := by
  cases p with
  | refl => rfl
  | next h _ => exact False.elim (nf ⟨_, h⟩)

theorem normalGoal (p : Steps t v) (nf : Normal v) : Join s t ↔ Reverse v s := by
  rw [reverse_iff]
  constructor
  · rintro ⟨y, r, q⟩
    obtain ⟨w, vy, yw⟩ := confluence p q
    obtain rfl := fixedNormal nf vy
    exact r.trans yw
  · exact fun h => ⟨v, h, p⟩

/-- Minimality requires decoding every smaller index; a code rejected by a
bounded decoder does not constitute a disequality proof. -/
def Least (read : Nat → Option Term) (goal : Term) (m : Nat) : Prop :=
  (∃ t, read m = some t ∧ Join t goal) ∧
  ∀ i, i < m → ∃ t, read i = some t ∧ ¬ Join t goal

variable {read : Nat → Option Term}

theorem least_le (h : Least read goal m) (e : read n = some t) (j : Join t goal) : m ≤ n := by
  by_cases lt : n < m
  · obtain ⟨s, a, b⟩ := h.2 n lt
    obtain rfl := Option.some.inj (a.symm.trans e)
    exact False.elim (b j)
  · omega

def Excluded (t v : Term) : Prop :=
  (¬ HasNormalForm t) ∨ ∃ u, Steps t u ∧ Normal u ∧ u ≠ v

theorem excluded_iff (p : Steps goal v) (nf : Normal v) :
    Excluded t v ↔ ¬ Join t goal := by
  rw [normalGoal p nf, reverse_iff]
  constructor
  · intro h q
    rcases h with neg | ⟨u, r, nu, ne⟩
    · exact neg ⟨v, q, nf⟩
    · obtain ⟨z, f, g⟩ := confluence q r
      exact ne ((fixedNormal nu g).symm.trans (fixedNormal nf f))
  · intro h
    by_cases q : HasNormalForm t
    · obtain ⟨u, r, nu⟩ := q
      exact .inr ⟨u, r, nu, by rintro rfl; contradiction⟩
    · exact .inl q

theorem minimum (goalPath : Steps goal v) (nf : Normal v)
    (win : read m = some t) (w : Steps t v)
    (smaller : ∀ i, i < m → ∃ s, read i = some s ∧ Excluded s v) :
    Least read goal m := by
  refine ⟨⟨t, win, v, w, goalPath⟩, ?_⟩
  intro i lt
  obtain ⟨s, h, e⟩ := smaller i lt
  exact ⟨s, h, (excluded_iff goalPath nf).mp e⟩

/-- LID 5 = `(λx y. x) I` reduces in one step to normal LID 6 = `λx. I`. -/
theorem minimum_five : decode 6 = some (lam I) ∧ Least decode (lam I) 5 := by
  refine ⟨rfl, minimum .refl (irreducible rfl) (t := app (lam (lam (var 1))) I)
    rfl (.next .root .refl) ?_⟩
  intro i h
  have cases5 : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by omega
  rcases cases5 with rfl | rfl | rfl | rfl | rfl
  · exact ⟨I, rfl, .inr ⟨I, .refl, irreducible rfl, by decide⟩⟩
  · exact ⟨app I I, rfl, .inr ⟨I, .next .root .refl, irreducible rfl, by decide⟩⟩
  · exact ⟨lam (lam (var 1)), rfl, .inr ⟨_, .refl, irreducible rfl, by decide⟩⟩
  · exact ⟨app (app I I) I, rfl, .inr ⟨I, .next (.left .root) (.next .root .refl),
      irreducible rfl, by decide⟩⟩
  · exact ⟨delta, rfl, .inr ⟨_, .refl, irreducible rfl, by decide⟩⟩

-- Once disjoint argument occurrences are grouped, each block can be kept or
-- replaced; the optimal suffix serves both branches by monotonicity.
namespace Cursor
abbrev Affine := Nat × Nat
abbrev Block := Affine × Affine
def eval (p : Affine) (q : Nat) : Nat := p.1 + p.2 * q

theorem mono (p : Affine) (h : x ≤ y) : eval p x ≤ eval p y :=
  Nat.add_le_add_left (Nat.mul_le_mul_left p.2 h) _

def all (q : Nat) : List Block → List Nat
  | [] => [q]
  | p :: ps => (all q ps).map (eval p.1) ++ (all q ps).map (eval p.2)

def best (q : Nat) : List Block → Nat
  | [] => q
  | p :: ps =>
    let m := best q ps
    min (eval p.1 m) (eval p.2 m)

theorem optimal (q : Nat) (ps : List Block) :
    best q ps ∈ all q ps ∧ ∀ x ∈ all q ps, best q ps ≤ x := by
  induction ps with
  | nil => simp [best, all]
  | cons p ps ih =>
    rw [best, all]
    constructor
    · apply List.mem_append.mpr
      rcases Nat.le_total (eval p.1 (best q ps)) (eval p.2 (best q ps)) with h | h
      · rw [Nat.min_eq_left h]
        exact .inl (List.mem_map.mpr ⟨_, ih.1, rfl⟩)
      · rw [Nat.min_eq_right h]
        exact .inr (List.mem_map.mpr ⟨_, ih.1, rfl⟩)
    · intro x hx
      rcases List.mem_append.mp hx with hx | hx
      · obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hx
        exact Nat.le_trans (Nat.min_le_left _ _) (mono _ (ih.2 v hv))
      · obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hx
        exact Nat.le_trans (Nat.min_le_right _ _) (mono _ (ih.2 v hv))
end Cursor

-- Regression checks: erasure, linear use, duplication, and capture avoidance.
#guard (sources [] I).contains (app I I)
#guard !(sources [] I).contains (app (lam I) I)
#guard (sources [I] I).contains (app (lam I) I)
#guard (sources [] (app I I)).contains (app delta I)
#guard (lower (lam (var 1))).isNone
#guard (lower (lam (var 2))) == some (lam (var 1))
#guard (sources [] (lam (var 1))).contains (app (lam (lam (var 1))) (var 0))
#guard !(sources [] I).contains (app (lam (lam (var 1))) (var 0))

end Limb.Theory.Inversion
