import Verify

/-!
Abstract closures for deferred normal-form verification.
Class `0` denotes terms normalizing to a variable-headed neutral normal form;
each nonzero class describes a closure with a typed environment. Proofs are
universal in the terms instantiating that environment, allowing deferred
composition without materializing the full normal-form tree.
-/
namespace Limb.Theory.Closures
open Limb.Trap Limb.Trap.Term Limb.Verify

abbrev EnvT := Nat → Term

def pushT (x : Term) (ρ : EnvT) : EnvT
  | 0 => x
  | i + 1 => ρ i

def up (ρ : EnvT) : EnvT := pushT (var 0) (lift 0 ∘ ρ)

def plug (ρ : EnvT) : Term → Term
  | var i => ρ i
  | lam b => lam (plug (up ρ) b)
  | app f a => app (plug ρ f) (plug ρ a)

theorem identityPlug (t : Term) : plug var t = t := by
  have eq : up var = var := by
    funext i; cases i <;> rfl
  induction t with
  | var _ => rfl
  | lam _ ih => rw [plug, eq, ih]
  | app _ _ ih ig => rw [plug, ih, ig]

theorem liftPlug (t : Term) (d : Nat) (ρ : EnvT) :
    lift d (plug ρ t) = plug (lift d ∘ ρ) t := by
  induction t generalizing d ρ with
  | var _ => rfl
  | lam _ ih =>
    have eq : lift (d + 1) ∘ up ρ = up (lift d ∘ ρ) := by
      funext i
      cases i with
      | zero => rfl
      | succ i => exact (lift_lift (ρ i) (Nat.zero_le d)).symm
    rw [plug, lift, ih, eq, plug]
  | app _ _ ih ig => rw [plug, lift, ih, ig, plug]

theorem substPlug (t : Term) (d : Nat) (a : Term) (ρ : EnvT) :
    subst d a (plug ρ t) = plug (subst d a ∘ ρ) t := by
  induction t generalizing d a ρ with
  | var _ => rfl
  | lam _ ih =>
    have eq : subst (d + 1) (lift 0 a) ∘ up ρ = up (subst d a ∘ ρ) := by
      funext i
      cases i with
      | zero => rfl
      | succ i => exact (lift_sub_lo (ρ i) a (Nat.zero_le d)).symm
    rw [plug, subst, ih, eq, plug]
  | app _ _ ih ig => rw [plug, subst, ih, ig, plug]

theorem enter (a b : Term) (ρ : EnvT) :
    subst 0 a (plug (up ρ) b) = plug (pushT a ρ) b := by
  rw [substPlug]
  have eq : subst 0 a ∘ up ρ = pushT a ρ := by
    funext i
    cases i with
    | zero => rfl
    | succ i => exact sub_lift (ρ i) a 0
  rw [eq]

theorem liftSteps (p : Steps t u) : Steps (lift d t) (lift d u) := by
  induction p with
  | refl => exact .refl
  | next h _ ih => exact (h.par.weaken d).steps.trans ih

def weak : Term → Bool
  | lam _ => false
  | _ => true

theorem weakLift (t : Term) (d : Nat) : weak (lift d t) = weak t := by
  cases t <;> rfl

theorem redLift (t : Term) (d : Nat) : reducible (lift d t) = reducible t := by
  induction t generalizing d with
  | var _ => rfl
  | lam _ ih => exact ih _
  | app f a ih ig =>
    have e : rootRedex (app (lift d f) (lift d a)) = rootRedex (app f a) := by
      cases f <;> rfl
    rw [lift, reducible, e, ih, ig, reducible]

abbrev Table := Array (Term × List Nat)

inductive V where
  | leaf (t : Term)
  | pack (env : Nat → V)

abbrev Inputs := Nat → V
abbrev Expr := Inputs → V
abbrev Finish := V → Term

/-- Projections used exclusively for their matching `Sem` class. -/
def tree : V → Term
  | .leaf t => t
  | .pack _ => var 0

def unpack : V → Inputs
  | .leaf _ => fun _ => .leaf (var 0)
  | .pack σ => σ

def shift : V → V
  | .leaf t => .leaf (lift 0 t)
  | .pack σ => .pack (fun i => shift (σ i))

def consV (v : V) (σ : Inputs) : Inputs
  | 0 => v
  | i + 1 => σ i

def extend (v : V) : Inputs := consV (.leaf (var 0)) (shift ∘ unpack v)

inductive Sem (T : Table) : Nat → Term → V → Prop where
  | neutral (r : reducible t = false) (w : weak t = true) : Sem T 0 t (.leaf t)
  | closure (h : T[i]? = some (b, Γ)) (ρ : EnvT) (σ : Inputs)
      (env : ∀ j k, Γ[j]? = some k → Sem T k (ρ j) (σ j)) :
      Sem T (i + 1) (plug ρ (lam b)) (.pack σ)
  | pre (s : Steps t u) (h : Sem T i u v) : Sem T i t v

variable {T : Table} {Γ : List Nat}

def Matches (T : Table) (Γ : List Nat) (ρ : EnvT) (σ : Inputs) : Prop :=
  ∀ j k, Γ[j]? = some k → Sem T k (ρ j) (σ j)

def Evaluates (T : Table) (Γ : List Nat) (t : Term) (i : Nat) (e : Expr) : Prop :=
  ∀ ρ σ, Matches T Γ ρ σ → Sem T i (plug ρ t) (e σ)

def Finishes (T : Table) (i : Nat) (f : Finish) : Prop :=
  ∀ t v, Sem T i t v → Steps t (f v) ∧ Normal (f v)

theorem Sem.raise (h : Sem T i t v) : Sem T i (lift 0 t) (shift v) := by
  induction h with
  | neutral r w => exact .neutral ((redLift _ _).trans r) ((weakLift _ _).trans w)
  | closure h ρ σ _ ih =>
    rw [liftPlug]
    exact .closure h _ (shift ∘ σ) ih
  | pre s _ ih => exact .pre (liftSteps s) ih

theorem Sem.expose (h : Sem T n t v) :
    (n = 0 → Steps t (tree v) ∧ reducible (tree v) = false ∧ weak (tree v) = true) ∧
    (∀ i b Γ, n = i + 1 → T[i]? = some (b, Γ) →
      ∃ ρ, Matches T Γ ρ (unpack v) ∧ Steps t (plug ρ (lam b))) := by
  induction h with
  | neutral r w => exact ⟨fun _ => ⟨.refl, r, w⟩, by intros; contradiction⟩
  | @closure i b Γ e ρ σ h _ =>
    refine ⟨by intros; contradiction, ?_⟩
    rintro j c Δ h' e'
    cases Nat.succ.inj h'
    rw [e] at e'
    cases e'
    exact ⟨ρ, h, .refl⟩
  | pre s _ ih =>
    constructor
    · intro e; obtain ⟨p, r, w⟩ := ih.1 e; exact ⟨s.trans p, r, w⟩
    · intro i b Γ e h; obtain ⟨ρ, g, p⟩ := ih.2 i b Γ e h; exact ⟨ρ, g, s.trans p⟩

theorem Matches.add (h : Matches T Γ ρ σ) (r : Sem T i a v) :
    Matches T (i :: Γ) (pushT a ρ) (consV v σ) := by
  intro j k e
  cases j with
  | zero =>
    have q : some i = some k := e
    cases q
    exact r
  | succ j => exact h j k e

theorem finZero : Finishes T 0 tree := by
  intro t v h
  obtain ⟨s, r, _⟩ := h.expose.1 rfl
  exact ⟨s, irreducible r⟩

def closeBody (e : Expr) (f : Finish) : Finish := fun v => lam (f (e (extend v)))

theorem finClos (e : T[i]? = some (b, Γ)) (ev : Evaluates T (0 :: Γ) b k x)
    (fin : Finishes T k f) : Finishes T (i + 1) (closeBody x f) := by
  intro t v h
  obtain ⟨ρ, g, p⟩ := h.expose.2 i b Γ rfl e
  have q : Matches T Γ (lift 0 ∘ ρ) (shift ∘ unpack v) := fun j y eq => (g j y eq).raise
  have z : Sem T 0 (var 0) (.leaf (var 0)) := .neutral rfl rfl
  obtain ⟨s, r⟩ := fin _ _ (ev _ _ (q.add z))
  refine ⟨p.trans (s.context lam Beta.body), ?_⟩
  rintro ⟨_, step⟩
  cases step with
  | body w => exact r ⟨_, w⟩

def inert (x y : Expr) (g : Finish) : Expr :=
  fun σ => .leaf (app (tree (x σ)) (g (y σ)))

theorem appZero (p : Evaluates T Γ f 0 x) (q : Evaluates T Γ a j y)
    (fin : Finishes T j g) : Evaluates T Γ (app f a) 0 (inert x y g) := by
  intro ρ σ m
  obtain ⟨s, r, w⟩ := (p ρ σ m).expose.1 rfl
  obtain ⟨u, h⟩ := fin _ _ (q ρ σ m)
  have z : reducible (g (y σ)) = false := by
    cases e : reducible (g (y σ)) with
    | false => rfl
    | true => exact False.elim (hasBeta e h)
  refine .pre ((s.context (fun b => app b (plug ρ a)) Beta.left).trans
    (u.context (app (tree (x σ))) Beta.right)) (.neutral ?_ rfl)
  have e : rootRedex (app (tree (x σ)) (g (y σ))) = false := by
    cases eq : tree (x σ) <;> first | rfl | rw [eq] at w; contradiction
  rw [reducible, e, r, z]; rfl

def call (x y z : Expr) : Expr := fun σ => z (consV (y σ) (unpack (x σ)))

theorem appClos (p : Evaluates T Γ f (i + 1) x) (q : Evaluates T Γ a j y)
    (e : T[i]? = some (b, Δ)) (ev : Evaluates T (j :: Δ) b k z) :
    Evaluates T Γ (app f a) k (call x y z) := by
  intro ρ σ m
  obtain ⟨τ, g, s⟩ := (p ρ σ m).expose.2 i b Δ rfl e
  refine .pre ((s.context (fun u => app u (plug ρ a)) Beta.left).trans
    (.next .root .refl)) ?_
  rw [enter]
  exact ev _ _ (g.add (q ρ σ m))

def output (x : Expr) (f : Finish) : Unit → Term :=
  fun _ => f (x (fun i => .leaf (var i)))

theorem sound (ev : Evaluates T [] t i x) (h : Finishes T i f) :
    Steps t (output x f ()) ∧ Normal (output x f ()) := by
  have a : Matches T [] var (fun i => .leaf (var i)) := by simp [Matches]
  have v := h _ _ (ev _ _ a)
  rwa [identityPlug] at v

inductive Fact (T : Table) where
  | eval (Γ : List Nat) (t : Term) (i : Nat) (x : Expr) (p : Evaluates T Γ t i x)
  | fin (i : Nat) (f : Finish) (p : Finishes T i f)

def evAt (s : Array (Fact T)) (j : Nat) (env : List Nat) (t : Term) :
    Option {ix : Nat × Expr // Evaluates T env t ix.1 ix.2} := do
  let .eval ctx u i x p ← s[j]? | none
  if e : env = ctx then
    if h : t = u then return ⟨(i, x), by rw [e, h]; exact p⟩
    else none
  else none

def finAt (s : Array (Fact T)) (j i : Nat) : Option {f : Finish // Finishes T i f} := do
  let .fin k f h ← s[j]? | none
  if e : i = k then return ⟨f, by rw [e]; exact h⟩
  else none

def build (terms : Array Term) (s : Array (Fact T)) (data : List Nat) :
    Option (Fact T) := do
  match data with
  | 0 :: j :: ctx =>
    let some (var x) := terms[j]? | none
    match e : ctx[x]? with
    | none => none
    | some i => return .eval ctx (var x) i (fun σ => σ x) (fun _ _ m => m _ _ e)
  | 1 :: j :: i :: ctx =>
    let some (lam b) := terms[j]? | none
    if h : T[i]? = some (b, ctx) then
      return .eval ctx (lam b) (i + 1) V.pack (fun ρ σ m => .closure h ρ σ m)
    else none
  | 2 :: j :: p :: q :: r :: ctx =>
    let some (app f a) := terms[j]? | none
    let ⟨(i, x), h⟩ ← evAt s p ctx f
    let ⟨(k, y), g⟩ ← evAt s q ctx a
    match e : i with
    | 0 =>
      let ⟨w, finish⟩ ← finAt s r k
      return .eval ctx (app f a) 0 (inert x y w) (appZero (e ▸ h) g finish)
    | j + 1 =>
      match eq : T[j]? with
      | none => none
      | some (b, env) =>
        let ⟨(m, z), v⟩ ← evAt s r (k :: env) b
        have h1 : Evaluates T ctx f j.succ x := e ▸ h
        return .eval ctx (app f a) m (call x y z) (appClos h1 g eq v)
  | [3] => return .fin 0 tree finZero
  | [4, i, p, q] =>
    match e : T[i]? with
    | none => none
    | some (b, env) =>
      let ⟨(k, x), h⟩ ← evAt s p (0 :: env) b
      let ⟨f, g⟩ ← finAt s q k
      return .fin (i + 1) (closeBody x f) (finClos e h g)
  | _ => none

def accept (s : Array (Fact T)) (n p q : Nat) :
    Option {out : Unit → Term // ∃ t, decode n = some t ∧ Steps t (out ()) ∧ Normal (out ())} := do
  match e : decode n with
  | none => none
  | some t =>
    let ⟨(k, x), h⟩ ← evAt s p [] t
    let ⟨f, g⟩ ← finAt s q k
    return ⟨output x f, t, e, sound h g⟩

def readNode (s : Array Term) (data : List Nat) : Option Term := do
  match data with
  | [0, i] => return var i
  | [1, b] => return lam (← s[b]?)
  | [2, f, a] => return app (← s[f]?) (← s[a]?)
  | _ => none

end Limb.Theory.Closures
