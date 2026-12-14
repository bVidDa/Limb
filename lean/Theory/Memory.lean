import Theory.Schemes

/-!
Closed-subtree divergence memoization with two distinct strength levels:
- `W` (`NoWHNF`): no weak head normal form; reusable along any left spine.
- `F` (`¬ HasNormalForm`): no beta normal form; reusable at any required position.
Matches are checked on exact De Bruijn indices; numeric cache keys only locate
previously verified entries.
-/
namespace Limb.Theory.Memory
open Limb.Trap Limb.Trap.Term Limb.Verify Limb.Theory.Schemes

def NoWHNF (t : Term) : Prop := ∀ n, ¬ Limb.Height.Stops t n

theorem NoWHNF.bad (h : NoWHNF t) : ¬ HasNormalForm t := by
  intro nf
  obtain ⟨n, s⟩ := Limb.Height.standard nf
  exact h n s

theorem NoWHNF.spine (h : NoWHNF t) (p : Spine t v) : NoWHNF v := by
  intro _ s
  obtain ⟨n, _, r⟩ := p.project s
  exact h n r

theorem NoWHNF.before (h : NoWHNF u) (p : Steps t u) : NoWHNF t := by
  intro _ s
  obtain ⟨n, _, r⟩ := s.mono p
  exact h n r

theorem required (p : Limb.Recurrence.Needs t k v) (bad : ¬ HasNormalForm t) :
    ¬ HasNormalForm v := by
  rintro ⟨_, q, n⟩
  obtain ⟨w, r, h, _⟩ := Limb.Recurrence.project p q n
  exact bad ⟨w, r, h⟩

theorem rootOnly (p : Limb.Recurrence.Needs t k v) (eq : k = 0) : t = v := by
  subst k
  cases p
  rfl

/-- An `H` scheme verified at the root establishes `NoWHNF` for every instance. -/
theorem headFamily (cycle : Decreases true P P) (w : Term) :
    NoWHNF (subst 0 w P) := fun n => cycle.endless w n

/-- A head step followed by arbitrary beta steps returning to `t` along the left
spine proves `NoWHNF t` by strong induction on the head-step budget. -/
theorem loopHead (h : Limb.Height.Head t u) (p : Steps u v) (s : Spine t v) :
    NoWHNF t := by
  intro n
  induction n using Nat.strongRecOn with
  | ind _ ih =>
    intro stop
    obtain ⟨j, lt, q⟩ := stop.tail h
    obtain ⟨k, le, r⟩ := q.mono p
    obtain ⟨i, le', z⟩ := s.project r
    exact ih i (Nat.lt_of_le_of_lt (Nat.le_trans le' le) lt) z

def Claim (head : Bool) (t : Term) : Prop :=
  if head then NoWHNF t else ¬ HasNormalForm t

structure Entry where
  lid : Nat
  term : Term
  head : Bool
  decoded : readLid lid = some term
  closed : inScope 0 term = true
  fact : Claim head term

theorem Entry.bad (e : Entry) : ¬ HasNormalForm e.term := by
  have p := e.fact
  unfold Claim at p
  split at p
  · exact p.bad
  · exact p

/-- Seed entries: `S` verifies a literal head-step spine return; `H`/`R` delegate
to the parametric scheme verifier. -/
def seed (line : String) : Option Entry := do
  let kind :: id :: xs := line.trimAscii.toString.splitOn " " | none
  let n ← id.toNat?
  match dec : readLid n with
  | none => none
  | some t =>
    if scope : inScope 0 t = true then
      match kind, xs with
      | "S", [paths, left] =>
        let q :: qs ← parseSteps paths | none
        let ⟨u, h⟩ ← headStep t q
        let ⟨v, p⟩ ← walk u qs
        let ⟨b, s⟩ ← spine v (← parsePath left)
        if eq : b = t then
          return ⟨n, t, true, dec, scope, loopHead h p (eq ▸ s)⟩
        else none
      | "H", pre :: "r" :: left :: pat :: arg :: paths :: pos :: b :: rest =>
        if arg.contains ',' then
          let ⟨j, h⟩ ← checkLine line
          if eq : j = n then
            return ⟨n, t, false, dec, scope, by
              obtain ⟨u, d, bad⟩ := h
              rw [eq, dec] at d
              exact Option.some.inj d ▸ bad⟩
          else none
        else
          let m ← parsePhase pat paths pos b
          let w ← parseTerm arg
          guard (inScope 0 w)
          let ⟨v, p⟩ ← walk t (← parseSteps pre)
          let ⟨a, s⟩ ← spine v (← parsePath left)
          if eq : a = subst 0 w m.pattern then
            let cycle ← chain true m m.pattern (← parseRest rest)
            let h := headFamily cycle.down w
            return ⟨n, t, true, dec, scope, (h.spine (eq ▸ s)).before p⟩
          else none
      | _, _ =>
        let ⟨j, h⟩ ← checkLine line
        if eq : j = n then
          return ⟨n, t, false, dec, scope, by
            obtain ⟨u, d, bad⟩ := h
            rw [eq, dec] at d
            exact Option.some.inj d ▸ bad⟩
        else none
    else none

def reuse (e : Entry) (n : Nat) (path left : Path) : Option Entry := do
  match dec : readLid n with
  | none => none
  | some t =>
    if scope : inScope 0 t = true then
      let sel ← focus false 0 t path
      if head : e.head = true then
        let ⟨b, s⟩ ← spine sel.node left
        if eq : b = e.term then
          have sh : NoWHNF e.term := by simpa [Claim, head] using e.fact
          have h := sh.spine (v := sel.node) (eq ▸ s)
          if root : path = [] then
            return ⟨n, t, true, dec, scope, rootOnly sel.raw (by simp [root]) ▸ h⟩
          else
            return ⟨n, t, false, dec, scope, required sel.raw h.bad⟩
        else none
      else
        guard left.isEmpty
        if eq : sel.node = e.term then
          return ⟨n, t, false, dec, scope, required sel.raw (eq.symm ▸ e.bad)⟩
        else none
    else none

abbrev Cache := Std.HashMap Nat Entry

/-- `W` requires `NoWHNF` and `F` requires `¬ HasNormalForm`. A match under a
binder downgrades `W` to `F` and cannot be republished as `W`. -/
def check (cache : Cache) (line : String) : Option Entry := do
  match line.trimAscii.toString.splitOn " " with
  | [kind, id, src, path, left] =>
    guard (kind == "W" || kind == "F")
    let e ← cache[← src.toNat?]?
    let m ← reuse e (← id.toNat?) (← parsePath path) (← parsePath left)
    guard (m.head == (kind == "W"))
    return m
  | _ => seed line

#guard (seed "S 441 r r").isSome
#guard (seed "S 21185 r1 r1").isNone
#guard (seed "H 26026629 r r r aallaav1v1av0v0llaav1v1av0v0v0 lllaav1v1av0v0 r0,r r av0v0").isSome
#guard (do
  let o ← seed "S 441 r r"
  let w ← reuse o 883 [] [false]
  let f ← reuse o 126124 [false, true] []
  return w.head && !f.head && (reuse f 25347033 [] [false]).isNone &&
    (reuse o 21185 [true] []).isNone) == some true

def audit (stream : IO.FS.Stream) : IO Unit := do
  let some total := (← stream.getLine).trimAscii.toString.toNat?
    | throw (IO.userError "Missing entry count")
  let mut cache : Cache := {}
  let mut heads := 0
  for i in [:total] do
    let some e := check cache (← stream.getLine)
      | throw (IO.userError s!"Proof rejected at row {i + 1}")
    if cache.contains e.lid then throw (IO.userError s!"Duplicate LID {e.lid}")
    cache := cache.insert e.lid e
    if e.head then heads := heads + 1
  unless (← stream.getLine).isEmpty do throw (IO.userError "Trailing data after expected rows")
  IO.println s!"Memory verified: {total} entries ({heads} NoWHNF, {total - heads} non-normalizing)"

end Limb.Theory.Memory
