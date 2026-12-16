import Recurrence
import Height

/-!
Head-descent (`H`) and structural-recurrence (`R`) divergence certificate verifier.

Each route begins from the Lean-decoded LID. After a prefix of `k` beta-contractions,
a required subterm is selected (via optional `p<bits>`) and, for `H` certificates only,
one may descend the left application spine (via optional `q<zeros>`) to choose `T`:
- `R`: `T` reduces to a proper occurrence of `T` in a required position.
- `H`: `T` takes a head step followed by zero or more beta-steps to `T A_1 ... A_m` (`m ≥ 0`).
-/
namespace Limb.Routes
open Limb.Trap Limb.Trap.Term Limb.Verify

def spine (t : Term) : Term → Bool
  | app f a => decide (t = app f a) || spine t f
  | u => decide (t = u)

theorem projectSpine (p : spine t u = true) (s : Limb.Height.Stops u n) :
    ∃ k, k ≤ n ∧ Limb.Height.Stops t k := by
  induction u generalizing n with
  | var | lam =>
    simp [spine] at p
    exact ⟨_, Nat.le_refl _, p.symm ▸ s⟩
  | app _ _ ih _ =>
    simp only [spine, Bool.or_eq_true, decide_eq_true_eq] at p
    rcases p with eq | r
    · exact ⟨_, Nat.le_refl _, eq.symm ▸ s⟩
    obtain ⟨k, le, h⟩ := Limb.Height.project s rfl
    obtain ⟨j, le', z⟩ := ih r h
    exact ⟨j, Nat.le_trans le' le, z⟩

theorem grows (sel : spine t w = true) (h : Limb.Height.Head t u)
    (p : Steps u v) (q : spine t v = true) : ¬ HasNormalForm w := by
  have infinite (n : Nat) (s : Limb.Height.Stops t n) : False := by
    induction n using Nat.strongRecOn with
    | ind n ih =>
      obtain ⟨k, lt, b⟩ := s.tail h
      obtain ⟨j, le, c⟩ := b.mono p
      obtain ⟨i, le', d⟩ := projectSpine q c
      exact ih i (Nat.lt_of_le_of_lt (Nat.le_trans le' le) lt) d
  intro nf
  obtain ⟨_, s⟩ := Limb.Height.standard nf
  obtain ⟨_, _, a⟩ := projectSpine sel s
  exact infinite _ a

def headStep (t : Term) (p : Path) : Option {u : Term // Limb.Height.Head t u} :=
  match p, t with
  | [], app (lam b) a => some ⟨subst 0 a b, .root⟩
  | false :: q, app f a => do
    let ⟨u, h⟩ ← headStep f q
    return ⟨app u a, .left h⟩
  | _, _ => none

def neutral : (t : Term) → Option (PLift (Limb.Recurrence.Neutral t))
  | var _ => some ⟨.var⟩
  | app f _ => do
    let h ← neutral f
    return ⟨.ap h.down⟩
  | lam _ => none

def needs (t u : Term) : Option {k : Nat // Limb.Recurrence.Needs t k u} :=
  if eq : t = u then some ⟨0, eq ▸ Limb.Recurrence.Needs.here⟩ else
  match u with
  | var _ => none
  | lam b => do
    let ⟨k, h⟩ ← needs t b
    return ⟨k + 1, .under h⟩
  | app f a => do
    let z ← neutral f
    match needs t a with
    | some ⟨k, h⟩ => return ⟨k + 1, .arg z.down h⟩
    | none =>
      let ⟨k, h⟩ ← needs t f
      return ⟨k + 1, .funPart z.down h⟩

def selectTerm (t : Term) : Path → Option Term
  | [] => some t
  | bit :: ps =>
    match bit, t with
    | false, lam b | false, app b _ => selectTerm b ps
    | true, app _ a => selectTerm a ps
    | _, _ => none

theorem required (p : Limb.Recurrence.Needs t k u) (bad : ¬ HasNormalForm t) :
    ¬ HasNormalForm u := by
  rintro ⟨v, q, nf⟩
  obtain ⟨w, r, h, _⟩ := Limb.Recurrence.project p q nf
  exact bad ⟨w, r, h⟩

def certify (t : Term) (head : Bool) (paths : List Path) (left : Path) :
    Option (PLift (¬ HasNormalForm t)) := do
  if head then
    let b ← selectTerm t left
    let p :: ps := paths | none
    let ⟨u, h⟩ ← headStep b p
    let ⟨v, q⟩ ← walk u ps
    if s : spine b t = true then
      if e : spine b v = true then return ⟨grows s h q e⟩ else none
    else none
  else
    guard left.isEmpty
    let ⟨u, p⟩ ← walk t paths
    let ⟨_k + 1, h⟩ ← needs t u | none
    return ⟨Limb.Recurrence.recurrence p h⟩

def verified (n : Nat) (head : Bool) (k : Nat) (paths : List Path)
    (requiredPath : Path := []) (left : Path := []) :
    Option (PLift (∃ t, decode n = some t ∧ ¬ HasNormalForm t)) := do
  match eq : decode n with
  | none => none
  | some t =>
    let ⟨u, p⟩ ← walk t (paths.take k)
    let b ← selectTerm u requiredPath
    let ⟨_, h⟩ ← needs b u
    let evidence ← certify b head (paths.drop k) left
    return ⟨⟨t, eq, backwards p (required h evidence.down)⟩⟩

#guard (verified 441 true 0 [[]]).isSome
#guard !(verified 21185 true 0 [[true]]).isSome
#guard !(verified 441 false 0 [[]]).isSome
#guard !(verified 0 false 0 []).isSome
#guard !(verified 21185 true 0 [[]] [true] []).isSome

/-- Optional selection fields `p<bits> q<zeros>` follow the first `k` prefix routes. -/
def parseProof (k : Nat) (parts : List String) : Option (List Path × Path × Path) := do
  let pre ← (parts.take k).mapM parsePath
  let rest := parts.drop k
  if let p :: q :: ps := rest then
    if p.startsWith "p" && q.startsWith "q" then
      let a ← parsePath ("r" ++ (p.drop 1).toString)
      let b ← parsePath ("r" ++ (q.drop 1).toString)
      guard (!b.contains true)
      return (pre ++ (← ps.mapM parsePath), a, b)
  return (pre ++ (← rest.mapM parsePath), [], [])

def audit (stream : IO.FS.Stream) (limit : Nat) (expected : Option Nat := none) : IO Unit := do
  let mut lower := 0
  let mut total := 0
  let mut heads := 0
  repeat
    let line ← stream.getLine
    if line.isEmpty then break
    match line.trimAscii.toString.splitOn " " with
    | [""] => continue
    | method :: id :: start :: rest =>
      let head := method == "H"
      let some n := id.toNat? | throw (IO.userError line)
      let some k := start.toNat? | throw (IO.userError line)
      let some (paths, sel, left) := parseProof k rest | throw (IO.userError line)
      unless (head || method == "R") && lower ≤ n && n < limit && k < paths.length do
        throw (IO.userError line)
      unless (verified n head k paths sel left).isSome do
        throw (IO.userError s!"Certificate rejected: {line}")
      lower := n + 1
      total := total + 1
      if head then heads := heads + 1
    | _ => throw (IO.userError s!"Malformed route line: {line}")
  if let some exp := expected then
    unless total == exp do
      throw (IO.userError s!"Unexpected count {total} != {exp}")
  IO.println s!"Lean 4.37.0 verified: {total} divergent LIDs in [0, {limit}) ({heads} head, {total - heads} recurrence)"

def routesMain (args : List String) : IO Unit := do
  match args with
  | [file, bound] =>
    let some limit := bound.toNat? | throw (IO.userError s!"Invalid limit: {bound}")
    audit (← openStream file) limit none
  | [file, bound, count] =>
    let some limit := bound.toNat? | throw (IO.userError s!"Invalid limit: {bound}")
    let some expected := count.toNat? | throw (IO.userError s!"Invalid expected count: {count}")
    audit (← openStream file) limit (some expected)
  | _ => throw (IO.userError "Usage: limb_verify routes <file|-> <limit> [expected]")

end Limb.Routes
