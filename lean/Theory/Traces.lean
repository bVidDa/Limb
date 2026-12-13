import Verify
import Theory.Tape

/-!
Shared normalization trace verifier.
Each row constructs a term node, a lift/substitution equality, or a `Steps`
derivation. Rows may be referenced repeatedly without duplicating proofs or
trees; every access re-checks row kind, parameters, and full term identity
via `Limb.Verify.same`.
-/
namespace Limb.Theory.Traces
open Limb.Trap Limb.Trap.Term Limb.Verify

def width : Term → Nat
  | var i => i + 1
  | lam b => width b - 1
  | app f a => max (width f) (width a)

def change (d : Nat) (arg : Option Term) (t : Term) : Term :=
  match arg with
  | none => lift d t
  | some a => subst d a t

theorem closed (bound : width t ≤ d) (arg : Option Term) : change d arg t = t := by
  induction t generalizing d arg with
  | var i =>
    have h : i < d := bound
    cases arg <;> simp [change, lift, subst, h]
  | lam _ ih =>
    simp only [width] at bound
    have h := ih (d := d + 1) (by omega)
    cases arg with
    | none => exact congrArg lam (h none)
    | some a => exact congrArg lam (h (some (lift 0 a)))
  | app f a ih ig =>
    have h := Nat.max_le.mp (show max (width f) (width a) ≤ d from bound)
    cases arg with
    | none => exact app_eq (ih h.1 none) (ig h.2 none)
    | some b => exact app_eq (ih h.1 (some b)) (ig h.2 (some b))

structure Node where
  t : Term
  w : Nat
  red : Bool
  hw : width t = w
  hr : reducible t = red

inductive TraceRow where
  | term (node : Node)
  | moved (d : Nat) (a : Option Term) (t u : Term) (p : change d a t = u)
  | beta (t u : Term) (p : Steps t u)

abbrev Store := Array TraceRow

def atN (s : Store) (i : Nat) : Option Node := do
  let .term n ← s[i]? | none
  return n

def atT (s : Store) (i : Nat) : Option Term := return (← atN s i).t

def sameT (x y : Term) : Option (PLift (x = y)) :=
  match same x y with
  | .isTrue h => some ⟨h⟩
  | .isFalse _ => none

def sameArg (x y : Option Term) : Option (PLift (x = y)) := do
  match hx : x, hy : y with
  | none, none => return ⟨hx.trans hy.symm⟩
  | some t, some u =>
    let ⟨e⟩ ← sameT t u
    return ⟨hx.trans ((congrArg some e).trans hy.symm)⟩
  | _, _ => none

def moved (s : Store) (i d : Nat) (a : Option Term) (t : Term) :
    Option {u : Term // change d a t = u} := do
  let .moved k b x y h ← s[i]? | none
  if e : d = k then
    let ⟨p⟩ ← sameArg a b
    let ⟨q⟩ ← sameT t x
    return ⟨y, by rw [e, p, q, h]⟩
  else none

def stepped (s : Store) (i : Nat) (t : Term) : Option {u : Term // Steps t u} := do
  let .beta x y h ← s[i]? | none
  let ⟨e⟩ ← sameT t x
  return ⟨y, by rw [e]; exact h⟩

def transform (s : Store) (d : Nat) (a : Option Term) (n : Node) (ps : List Nat) :
    Option {u : Term // change d a n.t = u} := do
  match ps, ht : n.t with
  | [], var i => return ⟨change d a (var i), by rw [ht]⟩
  | [], t =>
    if h : n.w ≤ d then
      return ⟨t, (closed (by rw [n.hw]; exact h) a).trans ht⟩
    else none
  | [p], lam b =>
    match ha : a with
    | some _ => none
    | none => do
      let ⟨c, e⟩ ← moved s p (d + 1) none b
      return ⟨lam c, by rw [ht, ha]; exact congrArg lam e⟩
  | [p, q], lam b =>
    match ha : a with
    | none => none
    | some x => do
      let ⟨y, h⟩ ← moved s p 0 none x
      let ⟨c, e⟩ ← moved s q (d + 1) (some y) b
      return ⟨lam c, by
        change lift 0 x = y at h
        change subst _ y b = c at e
        rw [ht, ha]
        change subst _ x (lam b) = _
        rw [subst, h, e]⟩
  | [p, q], app f b =>
    let ⟨g, h⟩ ← moved s p d a f
    let ⟨c, e⟩ ← moved s q d a b
    return ⟨app g c, by rw [ht]; cases a <;> exact app_eq h e⟩
  | _, _ => none

def reduce (s : Store) (t : Term) (ps : List Nat) : Option {u : Term // Steps t u} := do
  match ps, ht : t with
  | [], x => return ⟨x, by rw [ht]; exact .refl⟩
  | [p], lam b =>
    let ⟨c, h⟩ ← stepped s p b
    return ⟨lam c, by rw [ht]; exact h.context lam Beta.body⟩
  | [p, q], app f a =>
    let ⟨g, h⟩ ← stepped s p f
    let ⟨b, e⟩ ← stepped s q a
    return ⟨app g b, by
      rw [ht]
      exact (h.context (fun x => app x a) Beta.left).trans (e.context (app g) Beta.right)⟩
  | [p, q, r, k], app f a =>
    let ⟨lam g, h⟩ ← stepped s p f | none
    let ⟨b, e⟩ ← stepped s q a
    let ⟨x, v⟩ ← moved s r 0 (some b) g
    let ⟨u, i⟩ ← stepped s k x
    return ⟨u, by
      rw [ht]
      refine (h.context (fun z => app z a) Beta.left).trans ?_
      refine (e.context (app (lam g)) Beta.right).trans (.next .root ?_)
      change subst 0 b g = x at v
      rw [v]
      exact i⟩
  | _, _ => none

def checkRow (s : Store) (row : List Nat) : Option TraceRow := do
  match row with
  | [0, i, 0] => return .term ⟨var i, i + 1, false, rfl, rfl⟩
  | [1, i, 0] =>
    let b ← atN s i
    return .term ⟨lam b.t, b.w - 1, b.red, by rw [width, b.hw], b.hr⟩
  | [2, i, j] =>
    let f ← atN s i
    let a ← atN s j
    return .term ⟨app f.t a.t, max f.w a.w, rootRedex (app f.t a.t) || f.red || a.red,
      by rw [width, f.hw, a.hw], by rw [reducible, f.hr, a.hr]⟩
  | 5 :: i :: j :: ps =>
    let t ← atT s i
    let u ← atT s j
    let ⟨v, h⟩ ← reduce s t ps
    let ⟨e⟩ ← sameT u v
    return .beta t u (by rw [e]; exact h)
  | [8, i, j, p, q] =>
    let t ← atT s i
    let u ← atT s j
    let ⟨v, h⟩ ← stepped s p t
    let ⟨w, g⟩ ← stepped s q v
    let ⟨e⟩ ← sameT u w
    return .beta t u (by rw [e]; exact h.trans g)
  | op :: i :: d :: k :: j :: ps =>
    let a ← if op == 3 then pure none else if op == 4 then some <$> atT s k else none
    let t ← atN s i
    let u ← atT s j
    let ⟨v, h⟩ ← transform s d a t ps
    let ⟨e⟩ ← sameT u v
    return .moved d a t.t u (h.trans e.symm)
  | _ => none

def accept (s : Store) (n p j : Nat) :
    Option (PLift (∃ t, decode n = some t ∧ HasNormalForm t)) := do
  match h : decode n with
  | none => none
  | some t => do
    let ⟨u, r⟩ ← stepped s p t
    let v ← atN s j
    let ⟨e⟩ ← sameT u v.t
    if a : v.red = false then
      return ⟨t, h, u, r, by rw [e]; exact irreducible (v.hr.trans a)⟩
    else none

end Limb.Theory.Traces
