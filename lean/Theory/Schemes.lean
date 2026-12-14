import Recurrence
import Height

/-!
Parametric divergence scheme verifier for term families `P[w]`.
Free De Bruijn variable `0` in `P` denotes the parameter `w` (which may itself
reference outer variables); reduction steps are verified symbolically on `P`
before instantiation.

- `R` (recurrence): `P` produces `P[b]` strictly under a rigid required position.
- `H` (head): `P` takes a head step and reaches `P[b]` along the left spine.
In both cases `b` may reference the parameter and local binders; soundness
quantifies over all `w` without requiring a finite orbit for `b`.
-/
namespace Limb.Theory.Schemes
open Limb.Trap Limb.Trap.Term Limb.Verify Limb.Recurrence

theorem betaSub (p : Beta t u) (d : Nat) (w : Term) :
    Beta (subst d w t) (subst d w u) := by
  induction p generalizing d w with
  | root =>
    rw [sub_sub _ _ _ (Nat.zero_le d)]
    exact .root
  | body _ ih => exact .body (ih _ _)
  | left _ ih => exact .left (ih _ _)
  | right _ ih => exact .right (ih _ _)

theorem stepsSub (p : Steps t u) (d : Nat) (w : Term) :
    Steps (subst d w t) (subst d w u) := by
  induction p with
  | refl => exact .refl
  | next h _ ih => exact .next (betaSub h d w) ih

theorem headSub (p : Limb.Height.Head t u) (d : Nat) (w : Term) :
    Limb.Height.Head (subst d w t) (subst d w u) := by
  induction p with
  | root =>
    rw [sub_sub _ _ _ (Nat.zero_le d)]
    exact .root
  | left _ ih => exact .left ih

def inScope (d : Nat) : Term → Bool
  | var i => decide (i < d)
  | lam b => inScope (d + 1) b
  | app f a => inScope d f && inScope d a

theorem stable (h : inScope d t = true) (le : d ≤ j) (w : Term) : subst j w t = t := by
  induction t generalizing d j w with
  | var i =>
    have lt : i < d := of_decide_eq_true h
    simp [subst, Nat.lt_of_lt_of_le lt le]
  | lam _ ih => exact congrArg lam (ih (d := d + 1) h (Nat.succ_le_succ le) _)
  | app _ _ il ir =>
    obtain ⟨hl, hr⟩ := Bool.and_eq_true_iff.mp h
    exact app_eq (il hl le _) (ir hr le _)

/-- When `P` has only free variable `0`, substituting at depth `d` pushes
entirely into the new argument `b` without capturing outer binders. -/
theorem composeSub (h : inScope 1 P = true) (d : Nat) (w b : Term) :
    subst d w (subst 0 b P) = subst 0 (subst d w b) P := by
  rw [sub_sub _ _ _ (Nat.zero_le d), stable h (Nat.succ_le_succ (Nat.zero_le d))]

/-- The head of a required application must remain a variable after
instantiating the parameter; locally bound variables remain admissible. -/
def neutral (symbolic : Bool) (d : Nat) (t : Term) :
    Option (PLift (Limb.Recurrence.Neutral t ∧
      (symbolic = true → ∀ w, Limb.Recurrence.Neutral (subst d w t)))) :=
  match t with
  | var i =>
    if h : symbolic = true → i ≠ d then
      some ⟨.var, by
        intro s w
        simp only [subst, ite_eq_right (h s)]
        split <;> exact .var⟩
    else none
  | lam _ => none
  | app f _ => do
    let h ← neutral symbolic d f
    return ⟨.ap h.down.1, fun s w => .ap (h.down.2 s w)⟩

structure Focus (symbolic : Bool) (d : Nat) (t : Term) (k : Nat) where
  node : Term
  depth : Nat
  raw : Needs node k t
  allArgs : symbolic = true → ∀ w, ∃ z, Needs (subst depth z node) k (subst d w t)

def focus (symbolic : Bool) (d : Nat) (t : Term) (path : Path) :
    Option (Focus symbolic d t path.length) :=
  match path, t with
  | [], t => some ⟨t, d, .here, fun _ w => ⟨w, .here⟩⟩
  | false :: p, lam b => do
    let h ← focus symbolic (d + 1) b p
    return ⟨h.node, h.depth, .under h.raw, by
      intro s w
      obtain ⟨z, hz⟩ := h.allArgs s (lift 0 w)
      exact ⟨z, .under hz⟩⟩
  | bit :: p, app f a => do
    let n ← neutral symbolic d f
    if bit then
      let h ← focus symbolic d a p
      return ⟨h.node, h.depth, .arg n.down.1 h.raw, by
        intro s w
        obtain ⟨z, hz⟩ := h.allArgs s w
        exact ⟨z, .arg (n.down.2 s w) hz⟩⟩
    else
      let h ← focus symbolic d f p
      return ⟨h.node, h.depth, .funPart n.down.1 h.raw, by
        intro s w
        obtain ⟨z, hz⟩ := h.allArgs s w
        exact ⟨z, .funPart (n.down.2 s w) hz⟩⟩
  | _, _ => none

/-- Left-spine projection without descending under lambdas. -/
inductive Spine : Term → Term → Prop where
  | here : Spine t t
  | left : Spine t f → Spine t (app f a)

theorem Spine.project (h : Spine t u) (s : Limb.Height.Stops u n) :
    ∃ k, k ≤ n ∧ Limb.Height.Stops t k := by
  induction h generalizing n with
  | here => exact ⟨_, Nat.le_refl _, s⟩
  | left _ ih =>
    obtain ⟨j, le, a⟩ := Limb.Height.project s rfl
    obtain ⟨k, le', b⟩ := ih a
    exact ⟨k, Nat.le_trans le' le, b⟩

theorem Spine.sub (h : Spine t u) (w : Term) :
    Spine (subst 0 w t) (subst 0 w u) := by
  induction h with
  | here => exact .here
  | left _ ih => exact .left ih

def spine (t : Term) (p : Path) : Option {u : Term // Spine u t} :=
  match p, t with
  | [], t => some ⟨t, .here⟩
  | false :: q, app f _ => do
    let ⟨u, h⟩ ← spine f q
    return ⟨u, .left h⟩
  | _, _ => none

def headStep (t : Term) (p : Path) : Option {u : Term // Limb.Height.Head t u} :=
  match p, t with
  | [], app (lam b) a => some ⟨subst 0 a b, .root⟩
  | false :: q, app f a => do
    let ⟨u, h⟩ ← headStep f q
    return ⟨app u a, .left h⟩
  | _, _ => none

/-- Cost measure: normal-form size for `R`, head-step budget for `H`. -/
def Cost (head : Bool) (t : Term) (n : Nat) : Prop :=
  if head then Limb.Height.Stops t n else ∃ v, Steps t v ∧ Normal v ∧ size v = n

def Decreases (head : Bool) (P Q : Term) : Prop :=
  ∀ a n, Cost head (subst 0 a P) n →
    ∃ b k, k < n ∧ Cost head (subst 0 b Q) k

theorem Decreases.trans (p : Decreases h P Q) (q : Decreases h Q R) :
    Decreases h P R := by
  intro a n c
  obtain ⟨b, j, lt, d⟩ := p a n c
  obtain ⟨z, k, lt', e⟩ := q b j d
  exact ⟨z, k, Nat.lt_trans lt' lt, e⟩

theorem Decreases.endless (cycle : Decreases h P P) (a : Term) (n : Nat) :
    ¬ Cost h (subst 0 a P) n := by
  induction n using Nat.strongRecOn generalizing a with
  | ind n ih =>
    intro c
    obtain ⟨b, k, lt, d⟩ := cycle a n c
    exact ih k lt b d

theorem byHead (scope : inScope 1 Q = true) (h : Limb.Height.Head P u)
    (p : Steps u v) (s : Spine (subst 0 b Q) v) : Decreases true P Q := by
  intro w n c
  change Limb.Height.Stops _ _ at c
  obtain ⟨j, lt, a⟩ := c.tail (headSub h 0 w)
  obtain ⟨k, le, z⟩ := a.mono (stepsSub p 0 w)
  obtain ⟨i, le', t⟩ := (s.sub w).project z
  rw [composeSub scope] at t
  exact ⟨_, i, Nat.lt_of_le_of_lt (Nat.le_trans le' le) lt, t⟩

theorem bySize (scope : inScope 1 Q = true) (p : Steps P v) (pos : k > 0)
    (sel : Focus true 0 v k) (eq : sel.node = subst 0 b Q) : Decreases false P Q := by
  rintro w n ⟨x, q, nf, rfl⟩
  obtain ⟨_, s, e⟩ := confluence (stepsSub p 0 w) q
  obtain rfl := Limb.Recurrence.same e nf
  obtain ⟨z, h⟩ := sel.allArgs rfl w
  rw [eq, composeSub scope] at h
  obtain ⟨y, r, normal, le⟩ := Limb.Recurrence.project h s nf
  exact ⟨_, size y, by omega, y, r, normal, rfl⟩

structure Phase where
  pattern : Term
  paths : List Path
  pos : Path
  arg : Term

def phase (head : Bool) (m : Phase) (Q : Term) :
    Option (PLift (Decreases head m.pattern Q)) :=
  if scope : inScope 1 Q = true then
    if Limb.Height.uses 0 Q == 0 then none else
    match head with
    | true => do
      guard (inScope 1 m.arg)
      let p :: ps := m.paths | none
      let ⟨u, h⟩ ← headStep m.pattern p
      let ⟨v, q⟩ ← walk u ps
      let ⟨t, s⟩ ← spine v m.pos
      if eq : t = subst 0 m.arg Q then
        return ⟨byHead scope h q (eq ▸ s)⟩
      else none
    | false => do
      let ⟨v, p⟩ ← walk m.pattern m.paths
      let sel ← focus true 0 v m.pos
      guard (inScope (sel.depth + 1) m.arg)
      if pos : m.pos.length > 0 then
        if eq : sel.node = subst 0 m.arg Q then
          return ⟨bySize scope p pos sel eq⟩
        else none
      else none
  else none

def chain (head : Bool) (m : Phase) (endPattern : Term) :
    List Phase → Option (PLift (Decreases head m.pattern endPattern))
  | [] => phase head m endPattern
  | next :: rest => do
    let p ← phase head m next.pattern
    let q ← chain head next endPattern rest
    return ⟨p.down.trans q.down⟩

theorem initialCost (head : Bool) (nf : HasNormalForm t) (s : Spine b t)
    (eq : head = false → b = t) : ∃ n, Cost head b n := by
  cases head with
  | false =>
    rw [eq rfl]
    obtain ⟨v, p, h⟩ := nf
    exact ⟨size v, v, p, h, rfl⟩
  | true =>
    obtain ⟨_, a⟩ := Limb.Height.standard nf
    obtain ⟨j, _, z⟩ := s.project a
    exact ⟨j, z⟩

/-- Once a cycle back to the initial pattern is verified, divergence holds
simultaneously for every term instantiating the parameter. -/
theorem family (cycle : Decreases head P P) (a : Term) :
    ¬ HasNormalForm (subst 0 a P) := by
  intro nf
  obtain ⟨n, c⟩ := initialCost head nf .here (fun _ => rfl)
  exact cycle.endless a n c

theorem reject (cycle : Decreases head P P) (sel : Needs t k v)
    (s : Spine b t) (eq : head = false → b = t)
    (inst : b = subst 0 w P) : ¬ HasNormalForm v := by
  rintro ⟨x, p, nf⟩
  obtain ⟨y, q, h, _⟩ := Limb.Recurrence.project sel p nf
  obtain ⟨n, c⟩ := initialCost head ⟨y, q, h⟩ s eq
  exact cycle.endless w n (inst ▸ c)

/-- Extended decoder falling back to depth 512 when census depth 64 is exceeded. -/
def readLid (n : Nat) : Option Term :=
  match decode n with
  | some t => some t
  | none => do
    let (t, r) ← readTerm 512 n 0 false 0
    guard (r == 0)
    return t

theorem compatible (h : decode n = some t) : readLid n = some t := by
  rw [readLid, h]

def verified (n : Nat) (head : Bool) (pre : List Path) (required left : Path)
    (w : Term) (m : Phase) (rest : List Phase) :
    Option (PLift ((∃ t, readLid n = some t ∧ ¬ HasNormalForm t) ∧
      ∀ a, ¬ HasNormalForm (subst 0 a m.pattern))) := do
  match dec : readLid n with
  | none => none
  | some t =>
    let ⟨v, p⟩ ← walk t pre
    let sel ← focus false 0 v required
    guard (inScope sel.depth w)
    guard (head || left.isEmpty)
    let ⟨b, s⟩ ← spine sel.node left
    if eq : head = false → b = sel.node then
      if inst : b = subst 0 w m.pattern then
        let cycle ← chain head m m.pattern rest
        return ⟨⟨⟨t, dec, backwards p (reject cycle.down sel.raw s eq inst)⟩,
          family cycle.down⟩⟩
      else none
    else none

/-- Prefix notation parser (`vN`, `lT`, `aTU`) for scheme terms. -/
def parseTermAux : Nat → List Char → Option (Term × List Char)
  | 0, _ => none
  | k + 1, 'l' :: cs => do
    let (b, r) ← parseTermAux k cs
    return (lam b, r)
  | k + 1, 'a' :: cs => do
    let (f, tail) ← parseTermAux k cs
    let (a, r) ← parseTermAux k tail
    return (app f a, r)
  | _ + 1, 'v' :: cs => do
    let i ← (String.ofList (cs.takeWhile Char.isDigit)).toNat?
    return (var i, cs.dropWhile Char.isDigit)
  | _ + 1, _ => none

def parseTerm (s : String) : Option Term := do
  let (t, []) ← parseTermAux 512 s.toList | none
  return t

def parseSteps (s : String) : Option (List Path) :=
  if s == "-" then some [] else (s.splitOn ",").mapM parsePath

def parsePhase (t paths pos b : String) : Option Phase := do
  return ⟨← parseTerm t, ← parseSteps paths, ← parsePath pos, ← parseTerm b⟩

def parseRest : List String → Option (List Phase)
  | [] => some []
  | t :: paths :: pos :: b :: xs => do return (← parsePhase t paths pos b) :: (← parseRest xs)
  | _ => none

def checkLine (line : String) :
    Option {n : Nat // ∃ t, readLid n = some t ∧ ¬ HasNormalForm t} := do
  let kind :: id :: pre :: required :: left :: pat :: arg :: paths :: pos :: b :: xs :=
      line.trimAscii.toString.splitOn " " | none
  guard (kind == "H" || kind == "R")
  let n ← id.toNat?
  let result ← verified n (kind == "H") (← parseSteps pre) (← parsePath required)
    (← parsePath left) (← parseTerm arg) (← parsePhase pat paths pos b) (← parseRest xs)
  return ⟨n, result.down.1⟩

-- Two distinct H phases returning to `F F (w w)`; mutating the return breaks closure.
#guard (checkLine "H 13927852403 - r r aallaav1v1av0v0llaav1v1av0v0v0 lv0 r0 r v0 alaallaav1v1av0v0llaav1v1av0v0av0v0v0 r r av0v0").isSome
#guard (checkLine "H 13927852403 - r r aallaav1v1av0v0llaav1v1av0v0v0 lv0 r0 r v0 alaallaav1v1av0v0llaav1v1av0v0av0v0v0 r r v0").isNone

-- Reentry under two lambdas plus K's extra binder; index 2 instead of 3 captures.
#guard (checkLine "R 86857281 r,r r001 r aaalllav0aaav2v2lv2v2lllav0aaav2v2lv2v2v0lllav0aaav2v2lv2v2 lv2 r00,r0,r,r,r00100000,r0010000,r001000,r001000,r00100,r0010,r0010 r0011 lv3").isSome
#guard (checkLine "R 86857281 r,r r001 r aaalllav0aaav2v2lv2v2lllav0aaav2v2lv2v2v0lllav0aaav2v2lv2v2 lv2 r00,r0,r,r,r00100000,r0010000,r001000,r001000,r00100,r0010,r0010 r0011 lv2").isNone

-- Soundness rejections: non-neutral parameter head, invalid path, empty head steps.
#guard (checkLine "R 11624426264993 - r r av0aallav0aav1v1v0llav0aav1v1v0v0 llv0 r10,r1 r1 v0").isNone
#guard (checkLine "R 21185 - r1 r av0v0 lav0v0 r r1 v0").isNone
#guard (checkLine "H 0 - r r v0 lv0 - r v0").isNone

def audit (stream : IO.FS.Stream) (expected : Nat) : IO Unit := do
  let mut seen : Std.HashMap Nat Unit := {}
  let mut count := 0
  repeat
    let line ← stream.getLine
    if line.isEmpty then break
    if line.trimAscii.isEmpty then continue
    count := count + 1
    let some ⟨lid, _⟩ := checkLine line
      | throw (IO.userError s!"Scheme rejected at line {count}")
    if seen.contains lid then
      throw (IO.userError s!"Duplicate scheme LID {lid} at line {count}")
    unless count ≤ expected do
      throw (IO.userError s!"Scheme count exceeded {expected} at line {count}")
    seen := seen.insert lid ()
  unless count == expected do
    throw (IO.userError s!"Expected {expected} schemes, read {count}")
  IO.println s!"Verified {count} divergence schemes"

end Limb.Theory.Schemes
