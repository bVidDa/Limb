import Omega

/-!
Confluence-link and rigid-destination verifier between closed LIDs.
Each endpoint takes zero or more compressed-binder beta-steps to reach a common reduct
(link mode) or a rigid Ω-only destination (`--destinations` mode).
-/
namespace Limb.Links
open Limb.Trap Limb.Trap.Term Limb.Verify Limb.Omega

def Joined (n m : Nat) : Prop :=
  ∃ t u v, decode n = some t ∧ decode m = some u ∧ Steps t v ∧ Steps u v

theorem Joined.symm (h : Joined n m) : Joined m n := by
  obtain ⟨t, u, v, a, b, p, q⟩ := h
  exact ⟨u, t, v, b, a, q, p⟩

theorem Joined.trans (h : Joined n m) (g : Joined m k) : Joined n k := by
  obtain ⟨t, u, v, a, b, p, q⟩ := h
  obtain ⟨u', w, v', b', c, q', r⟩ := g
  have : u = u' := Option.some.inj (b.symm.trans b')
  subst u'
  obtain ⟨z, s, s'⟩ := confluence q q'
  exact ⟨t, w, z, a, c, p.trans s, r.trans s'⟩

/-- A normal form reachable from one endpoint is reachable from the other. -/
theorem Joined.transfer (h : Joined n m) (hn : decode n = some t) (hm : decode m = some u)
    (p : Steps t x) (nf : Normal x) : Steps u x := by
  obtain ⟨t', u', v, a, b, q, r⟩ := h
  have : t = t' := Option.some.inj (hn.symm.trans a)
  subst t'
  have : u = u' := Option.some.inj (hm.symm.trans b)
  subst u'
  obtain ⟨z, s, s'⟩ := confluence q p
  cases s' with
  | refl => exact r.trans s
  | next step _ => exact False.elim (nf ⟨_, step⟩)

theorem Joined.normalizes (h : Joined n m) (hn : decode n = some t) (hm : decode m = some u) :
    HasNormalForm t ↔ HasNormalForm u := by
  constructor
  · rintro ⟨x, p, nf⟩
    exact ⟨x, h.transfer hn hm p nf, nf⟩
  · rintro ⟨x, p, nf⟩
    exact ⟨x, h.symm.transfer hm hn p nf, nf⟩

/-- Compressed-binder redex contraction: only applications consume path bits;
abstractions preserve the remaining path. -/
def betaAt (t : Term) (p : Path) : Option {u : Term // Beta t u} :=
  match t with
  | var _ => none
  | lam b => do
    let ⟨u, h⟩ ← betaAt b p
    return ⟨lam u, .body h⟩
  | app f a =>
    match p with
    | [] =>
      match f with
      | lam b => some ⟨subst 0 a b, .root⟩
      | _ => none
    | false :: ps => do
      let ⟨u, h⟩ ← betaAt f ps
      return ⟨app u a, .left h⟩
    | true :: ps => do
      let ⟨u, h⟩ ← betaAt a ps
      return ⟨app f u, .right h⟩

/-- `"-"` denotes the empty path list; comma-separated compressed routes are applied sequentially. -/
def follow (t : Term) : List String → Option {u : Term // Steps t u}
  | [] => some ⟨t, .refl⟩
  | route :: rest => do
    guard (!route.isEmpty)
    let path ← parsePath (if route == "r" then "r" else "r" ++ route)
    let ⟨v, h⟩ ← betaAt t path
    let ⟨w, p⟩ ← follow v rest
    return ⟨w, .next h p⟩

def routes (s : String) : List String :=
  if s == "-" then [] else s.splitOn ","

def link (n m : Nat) (left right : String) : Option (PLift (Joined n m)) := do
  match hn : decode n, hm : decode m with
  | some t, some u =>
    let ⟨v, p⟩ ← follow t (routes left)
    let ⟨w, q⟩ ← follow u (routes right)
    if h : w = v then return ⟨⟨t, u, v, hn, hm, p, h ▸ q⟩⟩ else none
  | _, _ => none

def checkLine (line : String) (limit : Nat) : Bool := Id.run do
  let [n, m, left, right] := line.trimAscii.toString.splitOn " " | return false
  let some n := n.toNat? | return false
  let some m := m.toNat? | return false
  return n < limit && m < limit && n != m && (link n m left right).isSome

/-- Arrival at a rigid divergent destination uniquely determines the conversion class. -/
structure Arrival (n : Nat) (t : Term) : Prop where
  reaches : ∃ a, decode n = some a ∧ Steps a t
  rigid : Limb.Omega.rigid t = true

theorem Arrival.negative (h : Arrival n t) (ha : decode n = some a) :
    ¬ HasNormalForm a := by
  obtain ⟨b, hb, p⟩ := h.reaches
  obtain rfl := Option.some.inj (hb.symm.trans ha)
  exact backwards p (Limb.Omega.bad h.rigid)

theorem Arrival.classify (h : Arrival n t) (g : Arrival m u) :
    Joined n m ↔ t = u := by
  obtain ⟨a, ha, p⟩ := h.reaches
  obtain ⟨b, hb, q⟩ := g.reaches
  constructor
  · rintro ⟨a', b', w, ha', hb', s, r⟩
    obtain rfl := Option.some.inj (ha.symm.trans ha')
    obtain rfl := Option.some.inj (hb.symm.trans hb')
    exact Classical.byContradiction fun ne =>
      Limb.Omega.separation h.rigid g.rigid p q ne ⟨w, s, r⟩
  · rintro rfl
    exact ⟨a, b, t, ha, hb, p, q⟩

/-- Structural serialization key; distinct keys imply distinct terms without assuming decoder injectivity. -/
def key : Term → String
  | var i => "v" ++ toString i ++ ";"
  | lam b => "l" ++ key b
  | app f a => "a" ++ key f ++ key a

theorem Arrival.distinct (h : Arrival n t) (g : Arrival m u) (ne : key t ≠ key u) :
    ¬ Joined n m := fun j => ne (congrArg key ((h.classify g).mp j))

/-- Extended decoder (fuel 512) for external rigid destinations outside the census interval. -/
def target (n : Nat) : Option Term := do
  let (t, r) ← readTerm 512 n 0 false 0
  guard (r == 0)
  return t

def arrival (n : Nat) (t : Term) (route : String) : Option (PLift (Arrival n t)) := do
  match ha : decode n with
  | none => none
  | some a =>
    let ⟨b, p⟩ ← follow a (routes route)
    if h : b = t ∧ Limb.Omega.rigid t = true then
      return ⟨⟨⟨a, ha, h.1 ▸ p⟩, h.2⟩⟩
    else none

def destination (line : String) (limit : Nat) : Option (Nat × String) := do
  let [x, y, route] := line.trimAscii.toString.splitOn " " | none
  let n ← x.toNat?
  let m ← y.toNat?
  guard (n < limit)
  let t ← target m
  let _ ← arrival n t route
  return (m, key t)

#guard (destination "441 441 -" 442).isSome
#guard (destination "880599 441 00,00,00,0,0,r" 1000000).isSome
#guard (destination "441 883 -" 1000).isNone
#guard (destination "21185 21185 1" 100000).isNone
#guard (destination "21185 0 r" 100000).isNone

#guard checkLine "8 0 r -" 9
#guard checkLine "4 24 - 0" 25
#guard checkLine "13 3 1 0" 14
#guard checkLine "21185 0 r -" 21186
#guard checkLine "5293 441 r -" 5294
#guard checkLine "64829493 48622065 1,r r" 100000000
#guard !(checkLine "64829493 48622065 r,1 r" 100000000)
#guard !(checkLine "64829493 48622065 1,-,r r" 100000000)
#guard !(checkLine "64829493 48622065 1,,r r" 100000000)
#guard !(checkLine "8 0 0 -" 9)
#guard !(checkLine "8 0 r -" 8)
#guard !(checkLine "13 3 1 r" 14)
#guard !(checkLine "13 3 r1 0" 14)
#guard !(checkLine "21185 441 r -" 21186)
#guard !(checkLine "441 441 r -" 442)
#guard !(checkLine "8 0  -" 9)

def audit (stream : IO.FS.Stream) (expected limit : Nat) (distinct : Option Nat) : IO Unit := do
  let mut count := 0
  let mut seen : Std.HashMap String Nat := {}
  repeat
    let line ← stream.getLine
    if line.isEmpty then break
    count := count + 1
    if count > expected then throw (IO.userError "Too many lines")
    if distinct.isSome then
      let some (m, k) := destination line limit |
        throw (IO.userError s!"Invalid destination on line {count} ({line.trimAscii})")
      if let some prev := seen[k]? then
        if prev != m then throw (IO.userError "Two codes for the same destination tree")
      else seen := seen.insert k m
    else
      unless checkLine line limit do
        throw (IO.userError s!"Invalid link on line {count} ({line.trimAscii})")
  unless count == expected do
    throw (IO.userError s!"Expected {expected} entries, read {count}")
  if let some n := distinct then
    if n != seen.size then throw (IO.userError s!"Expected {n} distinct destinations, found {seen.size}")
    IO.println s!"Lean 4.37.0 verified: {count} arrivals to {n} distinct rigid destinations"
  else
    IO.println s!"Lean 4.37.0 verified: {count} links in [0, {limit})"

def linksMain (args : List String) : IO Unit := do
  let file :: total :: limit :: opts := args
    | throw (IO.userError "Usage: limb_verify links <file|-> <total> <limit> [--destinations <distinct>]")
  let distinct ← match opts with
    | [] => pure none
    | ["--destinations", n] => do
      let some k := n.toNat? | throw (IO.userError s!"Invalid distinct count: {n}")
      pure (some k)
    | _ => throw (IO.userError "Unknown option (expected --destinations <distinct>)")
  let some total := total.toNat? | throw (IO.userError s!"Invalid total: {total}")
  let some limit := limit.toNat? | throw (IO.userError s!"Invalid limit: {limit}")
  audit (← openStream file) total limit distinct

end Limb.Links
