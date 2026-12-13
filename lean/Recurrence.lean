import Verify

/-!
Non-termination by strict structural recurrence and parametric family recurrence.

If a reduct contains the origin again under a lambda or under a neutral variable head,
any normal form of that reduct must be strictly larger than the normal form of the origin.
Terms are compared literally by their De Bruijn indices.
-/
namespace Limb.Recurrence
open Limb.Trap Limb.Trap.Term

def size : Term → Nat
  | var _ => 1
  | lam b => size b + 1
  | app f a => size f + size a + 1

inductive Neutral : Term → Prop where
  | var : Neutral (var i)
  | ap : Neutral f → Neutral (app f a)

theorem Neutral.preserve (h : Neutral t) (p : Beta t u) : Neutral u := by
  induction h generalizing u with
  | var => cases p
  | ap hf ih =>
    cases p with
    | root => cases hf
    | left s => exact .ap (ih s)
    | right => exact .ap hf

theorem splitLam (s : Steps t v) (e : t = lam u) :
    ∃ b, v = lam b ∧ Steps u b := by
  induction s generalizing u with
  | refl => exact ⟨_, e, .refl⟩
  | next p _ ih =>
    rw [e] at p
    cases p with
    | body q =>
      obtain ⟨b, hv, r⟩ := ih rfl
      exact ⟨b, hv, .next q r⟩

theorem splitApp (s : Steps t v) (e : t = app f a) (h : Neutral f) :
    ∃ g b, v = app g b ∧ Steps f g ∧ Steps a b := by
  induction s generalizing f a with
  | refl => exact ⟨_, _, e, .refl, .refl⟩
  | next p _ ih =>
    rw [e] at p
    cases p with
    | root => cases h
    | left q =>
      obtain ⟨g, b, hv, r, z⟩ := ih rfl (h.preserve q)
      exact ⟨g, b, hv, .next q r, z⟩
    | right q =>
      obtain ⟨g, b, hv, r, z⟩ := ih rfl h
      exact ⟨g, b, hv, r, .next q z⟩

/-- Term `t` appears under `k` rigid constructors that survive every beta-reduction. -/
inductive Needs (t : Term) : Nat → Term → Prop where
  | here : Needs t 0 t
  | under : Needs t k b → Needs t (k + 1) (lam b)
  | arg : Neutral f → Needs t k a → Needs t (k + 1) (app f a)
  | funPart : Neutral f → Needs t k f → Needs t (k + 1) (app f a)

theorem project (h : Needs t k u) (s : Steps u v) (nf : Normal v) :
    ∃ w, Steps t w ∧ Normal w ∧ size w + k ≤ size v := by
  induction h generalizing v with
  | here => exact ⟨_, s, nf, Nat.le_refl _⟩
  | under _ ih =>
    obtain ⟨b, rfl, p⟩ := splitLam s rfl
    obtain ⟨w, q, n, le⟩ := ih p (by rintro ⟨_, x⟩; exact nf ⟨_, .body x⟩)
    exact ⟨w, q, n, by rw [size]; omega⟩
  | arg hf _ ih =>
    obtain ⟨g, b, rfl, _, p⟩ := splitApp s rfl hf
    obtain ⟨w, q, n, le⟩ := ih p (by rintro ⟨_, x⟩; exact nf ⟨_, .right x⟩)
    exact ⟨w, q, n, by rw [size]; omega⟩
  | funPart hf _ ih =>
    obtain ⟨g, b, rfl, p, _⟩ := splitApp s rfl hf
    obtain ⟨w, q, n, le⟩ := ih p (by rintro ⟨_, x⟩; exact nf ⟨_, .left x⟩)
    exact ⟨w, q, n, by rw [size]; omega⟩

theorem same (s : Steps t u) (n : Normal t) : t = u := by
  cases s with
  | refl => rfl
  | next p _ => exact False.elim (n ⟨_, p⟩)

theorem recurrence (p : Steps t u) (h : Needs t (k + 1) u) : ¬ HasNormalForm t := by
  rintro ⟨v, q, nf⟩
  obtain ⟨a, r, z⟩ := confluence p q
  obtain rfl := same z nf
  obtain ⟨w, s, n, le⟩ := project h r nf
  obtain ⟨b, x, y⟩ := confluence q s
  rw [same y n, same x nf] at le
  omega

/-- Parametric recurrence: any family `P : α → Term` where every instance reduces to a
strictly deeper required occurrence of another instance has no normal form. -/
theorem endless {α : Type} (P : α → Term)
    (step : ∀ a, ∃ b u k, Steps (P a) u ∧ Needs (P b) (k + 1) u) (a : α) :
    ¬ HasNormalForm (P a) := by
  rintro ⟨v, q, nf⟩
  suffices ∀ m a v, size v ≤ m → Steps (P a) v → Normal v → False from
    this _ a v (Nat.le_refl _) q nf
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro i t bound p normal
    obtain ⟨j, u, k, s, h⟩ := step i
    obtain ⟨w, r, z⟩ := confluence s p
    obtain rfl := same z normal
    obtain ⟨b, st, n, le⟩ := project h r normal
    exact ih (size b) (by omega) j b (Nat.le_refl _) st n

end Limb.Recurrence
