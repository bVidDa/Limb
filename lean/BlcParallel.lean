import BlcVerify

/-!
Parallel sharded BLC certificate auditor built directly on `Limb.BlcVerify.verifyBlcLine`.

Parses `T` safe-marking table lines once into an immutable `Array Batch.Table` and verifies
contiguous line chunks concurrently across `N` dedicated OS worker threads via `IO.asTask`,
enforcing global bitstring uniqueness (either via a global `Std.HashMap` or in O(1) RAM via
strict monotonic `prev < bits` under `--sorted`) and exact certificate count checking.
-/
open Limb.Verify Limb.BlcVerify
namespace Limb.BlcParallel

/-- Per-chunk result in `--sorted` O(1)-RAM mode. -/
structure ChunkSorted where
  first : String
  last : String
  count : Nat
  normals : Nat

/-- Per-chunk result in default HashMap-deduplicated mode. -/
structure ChunkUnsorted where
  bits : Array String
  normals : Nat

/-- Verify a contiguous chunk of non-`T` BLC lines in `--sorted` mode (strict `prev < bits`). -/
def verifyChunkSorted (tables : Array Batch.Table) (lines : Array String) :
    Except String (Option ChunkSorted) := Id.run do
  let mut first : Option String := none
  let mut prev : Option String := none
  let mut count := 0
  let mut normals := 0
  for line in lines do
    let tokens := line.trimAscii.toString.splitOn " "
    if tokens == [""] then continue
    let some verdict := verifyBlcLine tables tokens
      | return .error s!"BLC certificate rejected: {line}"
    let (bits, isNorm) := match verdict with
      | .normal b => (b, true)
      | .divergent b => (b, false)
    if let some p := prev then
      unless p < bits do
        return .error s!"Unsorted or duplicate BLC certificate: {bits} after {p}"
    if first.isNone then first := some bits
    prev := some bits
    count := count + 1
    if isNorm then normals := normals + 1
  match first, prev with
  | some f, some l => return .ok (some { first := f, last := l, count, normals })
  | _, _ => return .ok none

/-- Verify a contiguous chunk of non-`T` BLC lines, returning all verified bitstrings for global dedup. -/
def verifyChunkUnsorted (tables : Array Batch.Table) (lines : Array String) :
    Except String ChunkUnsorted := Id.run do
  let mut out : Array String := Array.mkEmpty lines.size
  let mut normals := 0
  for line in lines do
    let tokens := line.trimAscii.toString.splitOn " "
    if tokens == [""] then continue
    let some verdict := verifyBlcLine tables tokens
      | return .error s!"BLC certificate rejected: {line}"
    let (bits, isNorm) := match verdict with
      | .normal b => (b, true)
      | .divergent b => (b, false)
    out := out.push bits
    if isNorm then normals := normals + 1
  return .ok { bits := out, normals }

private def splitChunks (lines : Array String) (jobs : Nat) : Array (Array String) := Id.run do
  let n := lines.size
  if n == 0 then return #[]
  let parts := Nat.min n (Nat.max 1 jobs)
  let base := n / parts
  let rem := n % parts
  let mut out : Array (Array String) := Array.mkEmpty parts
  let mut start := 0
  for i in [:parts] do
    let len := base + if i < rem then 1 else 0
    out := out.push (lines.extract start (start + len))
    start := start + len
  return out

private def waitTask {α : Type} (t : Task (Except IO.Error α)) : IO α := do
  match ← IO.wait t with
  | .ok v => pure v
  | .error e => throw e

private def runChunkSorted (tables : Array Batch.Table) (ch : Array String) :
    IO (Option ChunkSorted) := do
  match verifyChunkSorted tables ch with
  | .ok v => pure v
  | .error msg => throw (IO.userError msg)

private def runChunkUnsorted (tables : Array Batch.Table) (ch : Array String) :
    IO ChunkUnsorted := do
  match verifyChunkUnsorted tables ch with
  | .ok v => pure v
  | .error msg => throw (IO.userError msg)

private def flushBatch (tables : Array Batch.Table) (batch : Array String) (jobs : Nat)
    (sorted : Bool) (seen : Std.HashMap String Unit) (prev : Option String)
    (count normals : Nat) : IO (Std.HashMap String Unit × Option String × Nat × Nat) := do
  let chunks := splitChunks batch jobs
  let mut seen := seen
  let mut prev := prev
  let mut count := count
  let mut normals := normals
  if sorted then
    let tasks ← chunks.mapM fun ch =>
      IO.asTask (prio := .dedicated) (runChunkSorted tables ch)
    for task in tasks do
      if let some cs := ← waitTask task then
        if let some p := prev then
          unless p < cs.first do
            throw (IO.userError s!"Unsorted or duplicate BLC certificate: {cs.first} after {p}")
        prev := some cs.last
        count := count + cs.count
        normals := normals + cs.normals
  else
    let tasks ← chunks.mapM fun ch =>
      IO.asTask (prio := .dedicated) (runChunkUnsorted tables ch)
    for task in tasks do
      let res ← waitTask task
      for b in res.bits do
        if seen.contains b then
          throw (IO.userError s!"Duplicate BLC certificate: {b}")
        seen := seen.insert b ()
      count := count + res.bits.size
      normals := normals + res.normals
  return (seen, prev, count, normals)

/-- Parallel bounded-memory streaming auditor over `stream` across `jobs` concurrent `IO.asTask` workers. -/
def auditBlcParallel (stream : IO.FS.Stream) (expected : Nat := 0)
    (jobs : Nat := 1) (sorted : Bool := false) : IO Unit := do
  if jobs ≤ 1 then
    auditBlc stream expected sorted
    return
  let batchCap := jobs * 4096
  let mut tables : Array Batch.Table := #[]
  let mut seen : Std.HashMap String Unit := {}
  let mut prev : Option String := none
  let mut count := 0
  let mut normals := 0
  let mut batch : Array String := Array.mkEmpty batchCap
  let mut eof := false
  repeat
    if !eof then
      let line ← stream.getLine
      if line.isEmpty then
        eof := true
      else
        let trimmed := line.trimAscii.toString
        if trimmed.isEmpty then
          continue
        if trimmed.startsWith "T " then
          if !batch.isEmpty then
            let (s', p', c', n') ← flushBatch tables batch jobs sorted seen prev count normals
            seen := s'; prev := p'; count := c'; normals := n'
            batch := Array.mkEmpty batchCap
          let some rs := parseRows ((trimmed.splitOn " ").drop 1)
            | throw (IO.userError s!"Invalid table line: {line}")
          tables := tables.push (Batch.prepareTable rs)
          continue
        batch := batch.push trimmed
    if (batch.size ≥ batchCap || eof) && !batch.isEmpty then
      let (s', p', c', n') ← flushBatch tables batch jobs sorted seen prev count normals
      seen := s'; prev := p'; count := c'; normals := n'
      batch := Array.mkEmpty batchCap
    if eof then break
  if expected > 0 then
    unless count == expected do
      throw (IO.userError s!"Unexpected BLC cert count {count} != {expected}")
  if normals == 0 then
    IO.println s!"Lean 4.37.0 verified: {count} non-normalizing BLC terms"
  else
    IO.println s!"Lean 4.37.0 verified: {count} BLC certificates ({normals} normal, {count - normals} divergent)"

private def parseBlcArgs : List String → Option (String × Nat × Nat × Bool)
  | args => go args none 0 1 false
where
  go : List String → Option String → Nat → Nat → Bool → Option (String × Nat × Nat × Bool)
    | [], some path, exp, jobs, sorted => some (path, exp, jobs, sorted)
    | [], none, _, _, _ => none
    | "--sorted" :: rest, path, exp, jobs, _ => go rest path exp jobs true
    | "--jobs" :: js :: rest, path, exp, _, sorted => do
      let j ← js.toNat?
      guard (j > 0)
      go rest path exp j sorted
    | "-j" :: js :: rest, path, exp, _, sorted => do
      let j ← js.toNat?
      guard (j > 0)
      go rest path exp j sorted
    | tok :: rest, none, exp, jobs, sorted =>
      if tok.startsWith "--" then none else go rest (some tok) exp jobs sorted
    | tok :: rest, some path, 0, jobs, sorted => do
      let n ← tok.toNat?
      go rest (some path) n jobs sorted
    | _, _, _, _, _ => none

/-- Entry point for `limb_verify blc <cert-file|-> [expected] [--jobs N] [--sorted]`. -/
def blcParallelMain (args : List String) : IO Unit := do
  let some (path, expected, jobs, sorted) := parseBlcArgs args
    | throw (IO.userError "Usage: limb_verify blc <cert-file|-> [expected] [--jobs N] [--sorted]")
  auditBlcParallel (← Limb.Verify.openStream path) expected jobs sorted

-- Compile-time checks on chunk verifiers (sorted + unsorted + duplicate/order rejection).
#guard
  let tbl := Batch.prepareTable
    [(1, some 0, 1), (0, none, 0), (0, some 1, 1), (0, some 1, 2), (2, some 2, 1)]
  let tables : Array Batch.Table := #[tbl]
  let l1 := "B 00010001101000011010 0 0"
  let l2 := "B 010001101000011010 0 0"
  let okSorted := match verifyChunkSorted tables #[l1, l2] with
    | .ok (some cs) => cs.count == 2 && cs.normals == 0
    | _ => false
  let badOrder := match verifyChunkSorted tables #[l2, l1] with
    | .error _ => true
    | _ => false
  let okUnsorted := match verifyChunkUnsorted tables #[l2, l1] with
    | .ok cu => cu.bits.size == 2 && cu.normals == 0
    | _ => false
  okSorted && badOrder && okUnsorted

end Limb.BlcParallel
