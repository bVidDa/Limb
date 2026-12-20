import Verify
import Routes
import Theory.Schemes
import Theory.Patterns
import Theory.Rates
import Theory.Unitaries
import Theory.Intersections
import Theory.IndSchemes
import Theory.CounterMarks
import Theory.IndexedMarks
import Theory.Towers2
import Theory.SimpleTypes
import Theory.DecoratedChurch
import Theory.NonErasing
import Theory.Ctl
import Theory.Relay
import BlcVerifyExt

/-!
Independent Lean 4 Binary Lambda Calculus (BLC) parser and certificate verifier.
Parses Tromp's prefix-free BLC bitstrings (`0`/`1` ASCII) directly into `Limb.Trap.Term`
(0-based De Bruijn indices, matching `limb-codec::blc` bit-for-bit) and proves soundness
of all 31 BLC tags (`B`, `BN`, `BH`, `BR`, `BP`, `BA`, `BS`, `BU`, `BNR`, `BI`, `BInd`,
`BC`, `BIx`, `BT2`, `BT`, `BE`, `BLI`, `BCTL`, `BRy`, `BW`, plus v1.2 `BIP`, `BTM`, `BHR`,
`BWM`, `BBL`, `BPT`, `BCL`, `BExp`, `BEndo`, `BDem`, `BSF`) with zero LID ceiling.
-/
open Limb.Trap Limb.Trap.Term Limb.Verify
namespace Limb.BlcVerify

/-- Count leading `'1'` bits terminated by `'0'`, returning the 0-based De Bruijn index. -/
abbrev countOnes := Limb.Theory.DecoratedChurch.countOnes

/-- Fuel-bounded recursive descent parser for BLC terms at binder depth `depth`. -/
abbrev parseBlcAux := Limb.Theory.DecoratedChurch.parseBlcAux

/-- Parse a closed BLC bitstring (`0`/`1`) into `Limb.Trap.Term` (exact consumption). -/
abbrev parseBlc := Limb.Theory.DecoratedChurch.parseBlc

/-- Core BLC non-termination verifier: `k` complete developments, optional beta `paths`,
followed by either a safe marking table (`some rows`) or periodic development (`none`, `period`). -/
def verifyBlc (bits : String) (k : Nat) (rows : Option (List Row)) (period : Nat := 1)
    (paths : List Path := []) : Bool :=
  match parseBlc bits with
  | none => false
  | some t =>
    match walk (iterDev k t) paths with
    | none => false
    | some ⟨u, _⟩ =>
      match rows with
      | some rs => check rs u
      | none => decide (0 < period) && reducible u && decide (iterDev period u = u)

/-- Soundness of `verifyBlc`: any accepted certificate proves the parsed BLC term has no β-NF. -/
theorem blcVerified {bits k rows period paths}
    (h : verifyBlc bits k rows period paths = true) :
    ∃ t, parseBlc bits = some t ∧ ¬ HasNormalForm t := by
  unfold verifyBlc at h
  cases e : parseBlc bits with
  | none => rw [e] at h; contradiction
  | some t =>
    rw [e] at h
    cases w : walk (iterDev k t) paths with
    | none => simp [w] at h
    | some pair =>
      obtain ⟨u, s⟩ := pair
      simp only [w] at h
      refine ⟨t, rfl, backwards ((iterDevSteps k t).trans s) ?_⟩
      cases rows with
      | some rs => exact sound h
      | none =>
        obtain ⟨left, b⟩ := Bool.and_eq_true_iff.mp h
        obtain ⟨pos, a⟩ := Bool.and_eq_true_iff.mp left
        exact periodic (of_decide_eq_true pos) (of_decide_eq_true b) (hasBeta a)

/-- Fast indexed table verifier over `Limb.Verify.Batch.Table`. -/
def verifyBlcTable (bits : String) (k : Nat) (p : Batch.Table) (paths : List Path) : Bool :=
  match parseBlc bits with
  | none => false
  | some t =>
    match walk (iterDev k t) paths with
    | none => false
    | some ⟨u, _⟩ => Batch.accepts p u

theorem verifyBlcTable_eq (bits : String) (k : Nat) (p : Batch.Table) (paths : List Path) :
    verifyBlcTable bits k p paths = verifyBlc bits k (some p.rows) 1 paths := by
  unfold verifyBlcTable verifyBlc
  rw [Batch.accepts_eq]

/-- Soundness of `verifyBlcTable` via exact equivalence with `verifyBlc`. -/
theorem blcTableVerified {bits k p paths}
    (h : verifyBlcTable bits k p paths = true) :
    ∃ t, parseBlc bits = some t ∧ ¬ HasNormalForm t :=
  blcVerified ((verifyBlcTable_eq bits k p paths).symm.trans h)

/-- Verify a BLC β-normalization witness (`BN <bits> <nf_bits|-> [r<path> ...]`). -/
def verifyBlcNormal (bits : String) (target : Option String) (paths : List Path) : Bool :=
  match parseBlc bits with
  | none => false
  | some t =>
    match walk t paths with
    | none => false
    | some ⟨u, _⟩ =>
      !(runMem (redD u)).val && match target with
      | none => true
      | some dest => decide (parseBlc dest = some u)

/-- Soundness of `verifyBlcNormal`: accepted `BN` lines prove β-normalization to `target`. -/
theorem blcNormalVerified {bits target paths}
    (h : verifyBlcNormal bits target paths = true) :
    ∃ t u, parseBlc bits = some t ∧ Steps t u ∧ Normal u ∧
      ∀ dest, target = some dest → parseBlc dest = some u := by
  unfold verifyBlcNormal at h
  cases e : parseBlc bits with
  | none => rw [e] at h; contradiction
  | some t =>
    rw [e] at h
    cases w : walk t paths with
    | none => simp [w] at h
    | some pair =>
      obtain ⟨u, s⟩ := pair
      simp only [w, Bool.and_eq_true, Bool.not_eq_true'] at h
      have er := (runMem (redD u)).property
      refine ⟨t, u, rfl, s, irreducible (er.symm.trans h.1), ?_⟩
      rintro dest rfl
      exact of_decide_eq_true h.2

/-- Verify a BLC head-descent (`BH`) or structural-recurrence (`BR`) route certificate. -/
def verifyBlcRoute (bits : String) (head : Bool) (k : Nat) (paths : List Path)
    (requiredPath : Path := []) (left : Path := []) :
    Option (PLift (∃ t, parseBlc bits = some t ∧ ¬ HasNormalForm t)) := do
  match eq : parseBlc bits with
  | none => none
  | some t =>
    let ⟨u, p⟩ ← walk t (paths.take k)
    let b ← Limb.Routes.selectTerm u requiredPath
    let ⟨_, h⟩ ← Limb.Routes.needs b u
    let evidence ← Limb.Routes.certify b head (paths.drop k) left
    return ⟨⟨t, eq, backwards p (Limb.Routes.required h evidence.down)⟩⟩

theorem blcRouteVerified {bits head k paths requiredPath left}
    (h : (verifyBlcRoute bits head k paths requiredPath left).isSome = true) :
    ∃ t, parseBlc bits = some t ∧ ¬ HasNormalForm t := by
  cases e : verifyBlcRoute bits head k paths requiredPath left with
  | none => rw [e] at h; contradiction
  | some res => exact res.down

/-- Verify a BLC DAG pattern recurrence certificate (`BP`). -/
def verifyBlcPattern (bits : String) (db : Array Limb.Theory.Patterns.Rule)
    (head : Bool) (before stem cycle : List Nat) :
    Option (PLift (∃ t, parseBlc bits = some t ∧ ¬ HasNormalForm t)) := do
  match eq : parseBlc bits with
  | none => none
  | some t =>
    let a ← Limb.Theory.Patterns.walk db false (Limb.Theory.Patterns.init t) before
    let b ← Limb.Theory.Patterns.walk db head a.pat stem
    let c ← Limb.Theory.Patterns.walk db head b.pat cycle
    if heq : c.pat = b.pat then
      if pos : 0 < c.delta then
        return ⟨t, eq, by
          rintro ⟨v, r, f⟩
          obtain ⟨_, _, m⟩ := a.ok (Limb.Recurrence.size v)
            ⟨t, Limb.Theory.Patterns.fits _ _, v, r, f, rfl⟩
          obtain ⟨_, j⟩ := Limb.Theory.Patterns.start head m
          obtain ⟨_, _, y⟩ := b.ok _ j
          have z : Limb.Theory.Patterns.Move head b.pat b.pat c.delta :=
            Eq.mp (congrArg (fun q => Limb.Theory.Patterns.Move head b.pat q c.delta) heq) c.ok
          exact z.loop pos y⟩
      else none
    else none

theorem blcPatternVerified {bits db head before stem cycle}
    (h : (verifyBlcPattern bits db head before stem cycle).isSome = true) :
    ∃ t, parseBlc bits = some t ∧ ¬ HasNormalForm t := by
  cases e : verifyBlcPattern bits db head before stem cycle with
  | none => rw [e] at h; contradiction
  | some res => exact res.down

/-- Verify a BLC affine-rate wrapper divergence certificate (`BA`). -/
def verifyBlcRate (bits : String) (pre : List Path) (lams extra p a b : Nat) :
    Option (PLift (∃ t, parseBlc bits = some t ∧ ¬ HasNormalForm t)) := do
  match eq : parseBlc bits with
  | none => none
  | some t =>
    let ⟨v, hw⟩ ← walk t pre
    match hl : Limb.Theory.Rates.stripLams lams v with
    | none => none
    | some u =>
      match he : Limb.Theory.Rates.stripExtra extra u with
      | some (app f g) =>
        if hfg : f = g then
          match hf : f with
          | lam body =>
            match hi : Limb.Theory.Rates.stripIter (p + 1) body with
            | some (lam z) =>
              if hsym : Limb.Theory.Rates.evalSym 0 z =
                  some (.y a (b + 1) 0 a (b + 1) (.zcap 0)) then
                return ⟨t, eq, backwards hw (Limb.Theory.Rates.stripLams_bad hl
                  (noNormalForm Limb.Theory.Rates.safe
                    (Limb.Theory.Rates.stripExtra_holds he (by
                      have hF : ∀ Γ, Limb.Theory.Rates.holds Γ
                          (lam (Limb.Theory.Rates.iter (p + 1) (var 0) (lam z))) (1, 0) :=
                        fun Γ => Limb.Theory.Rates.finish p (fun r => a * r + b + 1)
                          (fun r => Limb.Theory.Rates.function
                            (Limb.Theory.Rates.evalSym_takes hsym r))
                      rw [← hfg, hf, Limb.Theory.Rates.stripIter_eq hi]
                      exact Limb.Theory.Rates.use (hF initial) (hF initial)))))⟩
              else none
            | _ => none
          | _ => none
        else none
      | _ => none

theorem blcRateVerified {bits pre lams extra p a b}
    (h : (verifyBlcRate bits pre lams extra p a b).isSome = true) :
    ∃ t, parseBlc bits = some t ∧ ¬ HasNormalForm t := by
  cases e : verifyBlcRate bits pre lams extra p a b with
  | none => rw [e] at h; contradiction
  | some res => exact res.down

/-- Prefix-notation scheme term parser using dynamic fuel `s.length + 1` (no 512-node cap). -/
def parseSchemeTerm (s : String) : Option Term := do
  let cs := s.toList
  let (t, []) ← Limb.Theory.Schemes.parseTermAux (cs.length + 1) cs | none
  return t

def parseSchemePhase (t paths pos b : String) : Option Limb.Theory.Schemes.Phase := do
  return ⟨← parseSchemeTerm t, ← Limb.Theory.Schemes.parseSteps paths,
    ← parsePath pos, ← parseSchemeTerm b⟩

def parseSchemeRest : List String → Option (List Limb.Theory.Schemes.Phase)
  | [] => some []
  | t :: paths :: pos :: b :: xs => do
    return (← parseSchemePhase t paths pos b) :: (← parseSchemeRest xs)
  | _ => none

/-- Verify a BLC parametric divergence scheme certificate (`BS`). -/
def verifyBlcScheme (bits : String) (head : Bool) (pre : List Path) (required left : Path)
    (w : Term) (m : Limb.Theory.Schemes.Phase) (rest : List Limb.Theory.Schemes.Phase) :
    Option (PLift ((∃ t, parseBlc bits = some t ∧ ¬ HasNormalForm t) ∧
      ∀ a, ¬ HasNormalForm (subst 0 a m.pattern))) := do
  match eq : parseBlc bits with
  | none => none
  | some t =>
    let ⟨v, p⟩ ← walk t pre
    let sel ← Limb.Theory.Schemes.focus false 0 v required
    guard (Limb.Theory.Schemes.inScope sel.depth w)
    guard (head || left.isEmpty)
    let ⟨b, s⟩ ← Limb.Theory.Schemes.spine sel.node left
    if heq : head = false → b = sel.node then
      if inst : b = subst 0 w m.pattern then
        let cycle ← Limb.Theory.Schemes.chain head m m.pattern rest
        return ⟨⟨⟨t, eq, backwards p
          (Limb.Theory.Schemes.reject cycle.down sel.raw s heq inst)⟩,
          Limb.Theory.Schemes.family cycle.down⟩⟩
      else none
    else none

theorem blcSchemeVerified {bits head pre required left w m rest}
    (h : (verifyBlcScheme bits head pre required left w m rest).isSome = true) :
    ∃ t, parseBlc bits = some t ∧ ¬ HasNormalForm t := by
  cases e : verifyBlcScheme bits head pre required left w m rest with
  | none => rw [e] at h; contradiction
  | some res => exact res.down.1

/-- Verify a BLC unitary-rate infinite marking table certificate (`BU`). -/
def verifyBlcUnitary (bits : String) (pre : List Path) (lams extra : Nat) :
    Option (PLift (∃ t, parseBlc bits = some t ∧ ¬ HasNormalForm t)) := do
  match eq : parseBlc bits with
  | none => none
  | some t =>
    let ⟨v, hw⟩ ← walk t pre
    match hl : Limb.Theory.Rates.stripLams lams v with
    | none => none
    | some u =>
      match he : Limb.Theory.Rates.stripExtra extra u with
      | none => none
      | some w =>
        if hu : Limb.Theory.Unitaries.evalU [] w = some (0, 0) then
          return ⟨t, eq, backwards hw (Limb.Theory.Rates.stripLams_bad hl
            (noNormalForm Limb.Theory.Unitaries.uSafe
              (Limb.Theory.Unitaries.uStripExtra he
                (Limb.Theory.Unitaries.evalU_sound hu initial (fun _ _ _ h => by simp at h)))))⟩
        else none

theorem blcUnitaryVerified {bits pre lams extra}
    (h : (verifyBlcUnitary bits pre lams extra).isSome = true) :
    ∃ t, parseBlc bits = some t ∧ ¬ HasNormalForm t := by
  cases e : verifyBlcUnitary bits pre lams extra with
  | none => rw [e] at h; contradiction
  | some res => exact res.down

/-- Verify a BLC generalized nested-λ affine-rate certificate (`BNR`). -/
def verifyBlcNestedRate (bits : String) (pre : List Path) (lams extra p a b : Nat) :
    Option (PLift (∃ t, parseBlc bits = some t ∧ ¬ HasNormalForm t)) := do
  match eq : parseBlc bits with
  | none => none
  | some t =>
    let ⟨v, hw⟩ ← walk t pre
    match hl : Limb.Theory.Rates.stripLams lams v with
    | none => none
    | some u =>
      match he : Limb.Theory.Rates.stripExtra extra u with
      | some (app f g) =>
        if hfg : f = g then
          match hf : f with
          | lam body =>
            match hi : Limb.Theory.Rates.stripIter (p + 1) body with
            | some (lam z) =>
              if hsym : Limb.Theory.Unitaries.evalNested 0 z =
                  some (.y a (b + 1) 0 a (b + 1) (.zcap 0)) then
                return ⟨t, eq, backwards hw (Limb.Theory.Rates.stripLams_bad hl
                  (noNormalForm Limb.Theory.Rates.safe
                    (Limb.Theory.Rates.stripExtra_holds he (by
                      have hF : ∀ Γ, Limb.Theory.Rates.holds Γ
                          (lam (Limb.Theory.Rates.iter (p + 1) (var 0) (lam z))) (1, 0) :=
                        fun Γ => Limb.Theory.Rates.finish p (fun r => a * r + b + 1) fun r =>
                          Limb.Theory.Rates.function fun s k => by
                            obtain ⟨v, mv, hv⟩ := Limb.Theory.Unitaries.evalNested_sound hsym
                              (push (push Γ (some (Limb.Theory.Rates.C (r + 1) 0)))
                                (some (Limb.Theory.Rates.C s k))) rfl rfl
                            have veq : v = Limb.Theory.Rates.takes (a * r + b + 1) s k := by
                              by_cases hk : a * r + (b + 1) ≤ k
                              · obtain ⟨_, e⟩ := hv.1 hk
                                rw [e, Limb.Theory.Rates.takes, ite_eq_left (by omega)]
                                simp [Nat.add_assoc]
                              · have hb := hv.2 (by omega)
                                rw [Limb.Theory.Rates.takes, ite_eq_right (by omega)]
                                exact Prod.ext hb.1 (Nat.eq_zero_of_le_zero hb.2)
                            exact veq ▸ mv
                      rw [← hfg, hf, Limb.Theory.Rates.stripIter_eq hi]
                      exact Limb.Theory.Rates.use (hF initial) (hF initial)))))⟩
              else none
            | _ => none
          | _ => none
        else none
      | _ => none

theorem blcNestedRateVerified {bits pre lams extra p a b}
    (h : (verifyBlcNestedRate bits pre lams extra p a b).isSome = true) :
    ∃ t, parseBlc bits = some t ∧ ¬ HasNormalForm t := by
  cases e : verifyBlcNestedRate bits pre lams extra p a b with
  | none => rw [e] at h; contradiction
  | some res => exact res.down

/-- Verify a BLC finite mark-intersection certificate (`BI`). -/
def verifyBlcInter (bits : String) (rs : List Limb.Theory.Intersections.Row)
    (paths : List Path) : Bool :=
  match parseBlc bits with
  | none => false
  | some t =>
    match walk t paths with
    | none => false
    | some ⟨u, _⟩ => Limb.Theory.Intersections.check rs u

theorem blcInterVerified {bits rs paths}
    (h : verifyBlcInter bits rs paths = true) :
    ∃ t, parseBlc bits = some t ∧ ¬ HasNormalForm t := by
  unfold verifyBlcInter at h
  cases e : parseBlc bits with
  | none => rw [e] at h; contradiction
  | some t =>
    rw [e] at h
    cases w : walk t paths with
    | none => simp [w] at h
    | some pair =>
      obtain ⟨u, s⟩ := pair
      simp only [w] at h
      exact ⟨t, rfl, backwards s (Limb.Theory.Intersections.sound h)⟩

/-- Verify a BLC inductive parametric divergence scheme certificate (`BInd`). -/
def verifyBlcInd (bits : String) (args : List String) :
    Option (PLift (∃ t, parseBlc bits = some t ∧ ¬ HasNormalForm t)) := do
  match e : parseBlc bits with
  | none => none
  | some t =>
    let ⟨h⟩ ← Limb.Theory.IndSchemes.verifyIndTerm t args
    return ⟨t, e, h⟩

theorem blcIndVerified {bits args}
    (h : (verifyBlcInd bits args).isSome = true) :
    ∃ t, parseBlc bits = some t ∧ ¬ HasNormalForm t := by
  cases e : verifyBlcInd bits args with
  | none => rw [e] at h; contradiction
  | some res => exact res.down

/-- Verify a BLC counter-mark divergence certificate (`BC`). -/
def verifyBlcCounter (bits : String) (args : List String) :
    Option (PLift (∃ t, parseBlc bits = some t ∧ ¬ HasNormalForm t)) := do
  match e : parseBlc bits with
  | none => none
  | some t =>
    let ⟨h⟩ ← Limb.Theory.CounterMarks.verifyCounterTerm t args
    return ⟨t, e, h⟩

theorem blcCounterVerified {bits args}
    (h : (verifyBlcCounter bits args).isSome = true) :
    ∃ t, parseBlc bits = some t ∧ ¬ HasNormalForm t := by
  cases e : verifyBlcCounter bits args with
  | none => rw [e] at h; contradiction
  | some res => exact res.down

/-- Verify a BLC indexed-mark divergence certificate (`BIx`). -/
def verifyBlcIndexed (bits : String) (args : List String) :
    Option (PLift (∃ t, parseBlc bits = some t ∧ ¬ HasNormalForm t)) := do
  match e : parseBlc bits with
  | none => none
  | some t =>
    let ⟨h⟩ ← Limb.Theory.IndexedMarks.verifyIndexedTerm t args
    return ⟨t, e, h⟩

theorem blcIndexedVerified {bits args}
    (h : (verifyBlcIndexed bits args).isSome = true) :
    ∃ t, parseBlc bits = some t ∧ ¬ HasNormalForm t := by
  cases e : verifyBlcIndexed bits args with
  | none => rw [e] at h; contradiction
  | some res => exact res.down

/-- Verify a BLC Towers2 divergence certificate (`BT2`). -/
def verifyBlcTowers2 (bits : String) (args : List String) :
    Option (PLift (∃ t, parseBlc bits = some t ∧ ¬ HasNormalForm t)) := do
  match e : parseBlc bits with
  | none => none
  | some t =>
    let ⟨h⟩ ← Limb.Theory.Towers2.verifyTowers2Term t args
    return ⟨t, e, h⟩

theorem blcTowers2Verified {bits args}
    (h : (verifyBlcTowers2 bits args).isSome = true) :
    ∃ t, parseBlc bits = some t ∧ ¬ HasNormalForm t := by
  cases e : verifyBlcTowers2 bits args with
  | none => rw [e] at h; contradiction
  | some res => exact res.down

/-- `SN → HasNormalForm` for `BLI L` subterm-wrapper soundness. -/
theorem sn_hasNormalForm {t : Term} (h : Limb.Theory.LambdaI.SN t) : HasNormalForm t := by
  induction h with
  | intro x _ ih =>
    by_cases hred : ∃ y, Beta x y
    · obtain ⟨y, hy⟩ := hred
      obtain ⟨nf, s, hnf⟩ := ih y hy
      exact ⟨nf, .next hy s, hnf⟩
    · exact ⟨x, .refl, hred⟩

/-- Verify a BLC STLC simple-type normalization certificate (`BT H` / `BT G`). -/
def verifyBlcSimpleType (args : List String) : Bool :=
  Limb.Theory.SimpleTypes.verifyBlcSimpleTypeLine args

theorem blcSimpleTypeVerified {args} (h : verifyBlcSimpleType args = true) :
    ∃ bits spec t, Limb.Theory.SimpleTypes.splitBlcSimpleTypeArgs args = some (bits, spec) ∧
      Limb.Theory.SimpleTypes.parseBlc bits = some t ∧ HasNormalForm t :=
  Limb.Theory.SimpleTypes.verifyBlcSimpleTypeLine_sound h

/-- Verify a BLC EvenBlock normalization certificate (`BE pre` / `BE post`). -/
def verifyBlcEvenBlock (args : List String) : Bool :=
  Limb.Theory.DecoratedChurch.verifyBlcEvenBlockLine args

theorem blcEvenBlockVerified {args} (h : verifyBlcEvenBlock args = true) :
    ∃ bits spec t, Limb.Theory.DecoratedChurch.splitBlcEvenBlockArgs args = some (bits, spec) ∧
      Limb.Theory.DecoratedChurch.parseBlc bits = some t ∧ HasNormalForm t :=
  Limb.Theory.DecoratedChurch.verifyBlcEvenBlockLine_sound h

/-- Verify a BLC non-erasing lambda-I divergence certificate (`BLI <R|S|W|C|T>`). -/
def verifyBlcLambdaI (bits : String) (args : List String) :
    Option (PLift (∃ t, parseBlc bits = some t ∧ ¬ HasNormalForm t)) := do
  match e : parseBlc bits with
  | none => none
  | some t =>
    let ⟨h⟩ ← Limb.Theory.NonErasing.verifyLambdaITerm t args
    return ⟨t, e, h⟩

theorem blcLambdaIVerified {bits args} (h : (verifyBlcLambdaI bits args).isSome = true) :
    ∃ t, parseBlc bits = some t ∧ ¬ HasNormalForm t := by
  cases e : verifyBlcLambdaI bits args with
  | none => rw [e] at h; contradiction
  | some res => exact res.down

/-- Verify a BLC CPS Krivine-Full CTL divergence certificate (`BCTL`). -/
def verifyBlcCtl (bits : String) (args : List String) :
    Option (PLift (∃ t, parseBlc bits = some t ∧ ¬ HasNormalForm t)) := do
  match e : parseBlc bits with
  | none => none
  | some t =>
    let ⟨h⟩ ← Limb.Theory.Ctl.verifyCtlTerm t args
    return ⟨t, e, h⟩

theorem blcCtlVerified {bits args} (h : (verifyBlcCtl bits args).isSome = true) :
    ∃ t, parseBlc bits = some t ∧ ¬ HasNormalForm t := by
  cases e : verifyBlcCtl bits args with
  | none => rw [e] at h; contradiction
  | some res => exact res.down

/-- Verify a BLC Relay / DelayRates divergence certificate (`BRy <L|D>`). -/
def verifyBlcRelay (bits : String) (args : List String) :
    Option (PLift (∃ t, parseBlc bits = some t ∧ ¬ HasNormalForm t)) := do
  match e : parseBlc bits with
  | none => none
  | some t =>
    let ⟨h⟩ ← Limb.Theory.Relay.verifyRelayTerm t args
    return ⟨t, e, h⟩

theorem blcRelayVerified {bits args} (h : (verifyBlcRelay bits args).isSome = true) :
    ∃ t, parseBlc bits = some t ∧ ¬ HasNormalForm t := by
  cases e : verifyBlcRelay bits args with
  | none => rw [e] at h; contradiction
  | some res => exact res.down

/-- Parse a required/site path accepting `"-"`, `"r..."`, or raw `"0"/"1"` bitstrings. -/
def parseFlexPath (s : String) : Option Path :=
  if s == "-" then some []
  else
    let cs := match s.toList with | 'r' :: rest => rest | rest => rest
    cs.mapM fun c => match c with
      | '0' => some false
      | '1' => some true
      | _ => none

/-- Parse a `"-"` or comma-separated list of flexible paths for `BW` / `BLI L`. -/
def parseFlexSteps (s : String) : Option (List Path) :=
  if s == "-" then some []
  else (s.splitOn ",").mapM parseFlexPath

private def liftDiv (bits : String)
    (pf : Option (PLift (∃ t, parseBlc bits = some t ∧ ¬ HasNormalForm t))) :
    Option (Σ b : String, { t : Term // parseBlc b = some t ∧ ¬ HasNormalForm t }) := do
  let ⟨h⟩ ← pf
  match e : parseBlc bits with
  | none => none
  | some t =>
    return ⟨bits, ⟨t, e, by
      rcases h with ⟨t', ht', hd⟩
      exact (Option.some.inj (ht'.symm.trans e)) ▸ hd⟩⟩

private def buildPatternDb : List String → Array Limb.Theory.Patterns.Rule →
    Option (Array Limb.Theory.Patterns.Rule)
  | [], db => some db
  | r :: rs, db => do
    let [x, i, j] ← Limb.Theory.Patterns.codes r | none
    let d ← Limb.Theory.Patterns.rule db x i j
    buildPatternDb rs (db.push d)

/-- Constructively verify any non-wrapped atomic divergence certificate token list.
Explicitly excludes `BW` and `BLI L` so wrapper layers stay strictly 1-deep and total. -/
def verifyAtomDiv (tables : Array Batch.Table) (tokens : List String) :
    Option (Σ bits : String, { t : Term // parseBlc bits = some t ∧ ¬ HasNormalForm t }) :=
  match tokens with
  | "B" :: bits :: rounds :: spec :: rest => do
    let k ← rounds.toNat?
    guard (k ≤ 64)
    let paths ← rest.mapM parsePath
    match e : parseBlc bits with
    | none => none
    | some t =>
      match walk (iterDev k t) paths with
      | none => none
      | some ⟨u, s⟩ =>
        if spec.startsWith "-" then do
          let p ← (spec.drop 1).toString.toNat?
          guard (p > 0 && p ≤ 64)
          if hp : (decide (0 < p) && reducible u && decide (iterDev p u = u)) = true then
            let h1 := Bool.and_eq_true_iff.mp hp
            let h0 := Bool.and_eq_true_iff.mp h1.1
            return ⟨bits, ⟨t, e, backwards ((iterDevSteps k t).trans s)
              (periodic (of_decide_eq_true h0.1) (of_decide_eq_true h1.2) (hasBeta h0.2))⟩⟩
          else none
        else do
          let idx ← spec.toNat?
          let tbl ← tables[idx]?
          if ha : Batch.accepts tbl u = true then
            return ⟨bits, ⟨t, e, backwards ((iterDevSteps k t).trans s)
              (sound (by rwa [← Batch.accepts_eq]))⟩⟩
          else none
  | "BH" :: bits :: start :: rest => do
    let k ← start.toNat?
    let (paths, sel, left) ← Limb.Routes.parseProof k rest
    guard (k < paths.length)
    liftDiv bits (verifyBlcRoute bits true k paths sel left)
  | "BR" :: bits :: start :: rest => do
    let k ← start.toNat?
    let (paths, sel, left) ← Limb.Routes.parseProof k rest
    guard (k < paths.length)
    liftDiv bits (verifyBlcRoute bits false k paths sel left)
  | "BP" :: bits :: mode :: a :: b :: c :: rules => do
    guard (mode == "H" || mode == "R")
    let db ← buildPatternDb rules #[]
    let before ← Limb.Theory.Patterns.codes a
    let stem ← Limb.Theory.Patterns.codes b
    let cycle ← Limb.Theory.Patterns.codes c
    liftDiv bits (verifyBlcPattern bits db (mode == "H") before stem cycle)
  | "BA" :: bits :: start :: [ls, es, ps, as, bs] => do
    let pre ← Limb.Theory.Schemes.parseSteps start
    liftDiv bits (verifyBlcRate bits pre (← ls.toNat?) (← es.toNat?) (← ps.toNat?) (← as.toNat?) (← bs.toNat?))
  | "BS" :: kind :: blcBits :: pre :: required :: left :: pat :: arg :: paths :: pos :: b :: xs => do
    guard (kind == "H" || kind == "R")
    let preSteps ← Limb.Theory.Schemes.parseSteps pre
    let reqPath ← parsePath required
    let leftPath ← parsePath left
    let w ← parseSchemeTerm arg
    let ph ← parseSchemePhase pat paths pos b
    let more ← parseSchemeRest xs
    let ⟨h⟩ ← verifyBlcScheme blcBits (kind == "H") preSteps reqPath leftPath w ph more
    liftDiv blcBits (some ⟨h.1⟩)
  | "BU" :: bits :: start :: [ls, es] => do
    let pre ← Limb.Theory.Schemes.parseSteps start
    liftDiv bits (verifyBlcUnitary bits pre (← ls.toNat?) (← es.toNat?))
  | "BNR" :: bits :: start :: [ls, es, ps, as, bs] => do
    let pre ← Limb.Theory.Schemes.parseSteps start
    liftDiv bits (verifyBlcNestedRate bits pre (← ls.toNat?) (← es.toNat?) (← ps.toNat?) (← as.toNat?) (← bs.toNat?))
  | "BI" :: bits :: start :: rest => do
    guard (!rest.isEmpty)
    let pre ← Limb.Theory.Intersections.parseSteps start
    let rs ← rest.mapM Limb.Theory.Intersections.parseRow
    if hi : verifyBlcInter bits rs pre = true then
      liftDiv bits (some ⟨blcInterVerified hi⟩)
    else none
  | "BInd" :: kind :: blcBits :: rest => liftDiv blcBits (verifyBlcInd blcBits (kind :: rest))
  | "BC" :: kind :: blcBits :: rest => liftDiv blcBits (verifyBlcCounter blcBits (kind :: rest))
  | "BIx" :: kind :: blcBits :: rest => liftDiv blcBits (verifyBlcIndexed blcBits (kind :: rest))
  | "BT2" :: kind :: blcBits :: rest => liftDiv blcBits (verifyBlcTowers2 blcBits (kind :: rest))
  | "BLI" :: kind :: blcBits :: rest =>
    if kind == "L" then none else liftDiv blcBits (verifyBlcLambdaI blcBits (kind :: rest))
  | "BCTL" :: bits :: rest => liftDiv bits (verifyBlcCtl bits rest)
  | "BRy" :: kind :: blcBits :: rest => liftDiv blcBits (verifyBlcRelay blcBits (kind :: rest))
  | _ => Limb.BlcVerifyExt.verifyAtomDivV12 tokens

/-- Verify a 1-layer required-position wrapper (`BW <bits> <pre|-> <req_path> <inner_cert...>`). -/
def verifyBlcWrap (tables : Array Batch.Table) (bits pre req : String) (inner : List String) :
    Option (PLift (∃ t, parseBlc bits = some t ∧ ¬ HasNormalForm t)) := do
  let inner := match inner with | "|" :: xs => xs | xs => xs
  match e : parseBlc bits with
  | none => none
  | some t =>
    let prePaths ← parseFlexSteps pre
    let reqPath ← parseFlexPath req
    let ⟨u, hw⟩ ← walk t prePaths
    let b ← Limb.Routes.selectTerm u reqPath
    let ⟨_, hneed⟩ ← Limb.Routes.needs b u
    let ⟨_, ⟨s, _, hdiv⟩⟩ ← verifyAtomDiv tables inner
    if hs : s = b then
      return ⟨t, e, backwards hw (Limb.Routes.required hneed (hs ▸ hdiv))⟩
    else none

theorem blcWrapVerified {tables bits pre req inner}
    (h : (verifyBlcWrap tables bits pre req inner).isSome = true) :
    ∃ t, parseBlc bits = some t ∧ ¬ HasNormalForm t := by
  cases e : verifyBlcWrap tables bits pre req inner with
  | none => rw [e] at h; contradiction
  | some res => exact res.down

/-- Verify a 1-layer non-erasing lambda-I subterm wrapper (`BLI L <bits> <pre|-> <site|-> <k> <inner_cert...>`). -/
def verifyBlcLambdaIWrap (tables : Array Batch.Table) (bits pre site ks : String) (inner : List String) :
    Option (PLift (∃ t, parseBlc bits = some t ∧ ¬ HasNormalForm t)) := do
  let inner := match inner with | "|" :: xs => xs | xs => xs
  match e : parseBlc bits with
  | none => none
  | some t =>
    if hli : Limb.Theory.LambdaI.isLambdaI t = true then
      let prePaths ← parseFlexSteps pre
      let sitePath ← parseFlexPath site
      let k ← ks.toNat?
      guard (k ≤ 64)
      let ⟨u, hw⟩ ← walk t prePaths
      let ⟨s, hsub⟩ ← Limb.Theory.LambdaI.selectSub u sitePath
      let ⟨_, ⟨s', _, hdiv⟩⟩ ← verifyAtomDiv tables inner
      if hs : s' = iterDev k s then
        have hdiv_s : ¬ HasNormalForm s := backwards (iterDevSteps k s) (hs ▸ hdiv)
        return ⟨t, e, Limb.Theory.LambdaI.lambdaI_subterm_wrap_div hli hw hsub
          (fun hsn => hdiv_s (sn_hasNormalForm hsn))⟩
      else none
    else none

theorem blcLambdaIWrapVerified {tables bits pre site ks inner}
    (h : (verifyBlcLambdaIWrap tables bits pre site ks inner).isSome = true) :
    ∃ t, parseBlc bits = some t ∧ ¬ HasNormalForm t := by
  cases e : verifyBlcLambdaIWrap tables bits pre site ks inner with
  | none => rw [e] at h; contradiction
  | some res => exact res.down

/-- Outcome of verifying a single non-`T` BLC certificate line. -/
inductive LineVerdict where
  | normal (bits : String)
  | divergent (bits : String)
  deriving DecidableEq

private def dropPipe : List String → List String
  | "|" :: xs => xs
  | xs => xs

/-- Single-line BLC certificate verifier exported for both `auditBlc` and `BlcParallel`. -/
def verifyBlcLine (tables : Array Batch.Table) (tokens : List String) : Option LineVerdict :=
  match tokens with
  | "BN" :: bits :: target :: rest => do
    let paths ← rest.mapM parsePath
    let tgt := if target == "-" then none else some target
    if verifyBlcNormal bits tgt paths then some (.normal bits) else none
  | "BT" :: mode :: bits :: rest =>
    if verifyBlcSimpleType ("BT" :: mode :: bits :: rest) then some (.normal bits) else none
  | "BE" :: kind :: bits :: rest =>
    if verifyBlcEvenBlock ("BE" :: kind :: bits :: rest) then some (.normal bits) else none
  | "BExp" :: _ =>
    match Limb.BlcVerifyExt.verifyNormV12 tokens with
    | some ⟨bits, _⟩ => some (.normal bits)
    | none => none
  | "BEndo" :: _ =>
    match Limb.BlcVerifyExt.verifyNormV12 tokens with
    | some ⟨bits, _⟩ => some (.normal bits)
    | none => none
  | "BDem" :: _ =>
    match Limb.BlcVerifyExt.verifyNormV12 tokens with
    | some ⟨bits, _⟩ => some (.normal bits)
    | none => none
  | "BSF" :: _ =>
    match Limb.BlcVerifyExt.verifyNormV12 tokens with
    | some ⟨bits, _⟩ => some (.normal bits)
    | none => none
  | "BDN" :: _ =>
    match Limb.BlcVerifyExt.verifyNormV12 tokens with
    | some ⟨bits, _⟩ => some (.normal bits)
    | none => none
  | "BKAlg" :: _ =>
    match Limb.BlcVerifyExt.verifyNormV12 tokens with
    | some ⟨bits, _⟩ => some (.normal bits)
    | none => none
  | "BW" :: bits :: pre :: req :: rest =>
    if (verifyBlcWrap tables bits pre req rest).isSome then some (.divergent bits) else none
  | "BLI" :: "L" :: bits :: pre :: site :: ks :: rest =>
    if (verifyBlcLambdaIWrap tables bits pre site ks rest).isSome then some (.divergent bits) else none
  | "BEta" :: bits :: preK :: rest =>
    if (Limb.BlcVerifyExt.verifyBlcEta bits preK (verifyAtomDiv tables (dropPipe rest))).isSome then
      some (.divergent bits)
    else none
  | _ =>
    match verifyAtomDiv tables tokens with
    | some ⟨bits, _⟩ => some (.divergent bits)
    | none => none

theorem blcLineDivergentVerified {tables tokens bits}
    (h : verifyBlcLine tables tokens = some (.divergent bits)) :
    ∃ t, parseBlc bits = some t ∧ ¬ HasNormalForm t := by
  unfold verifyBlcLine at h
  split at h
  · rename_i bits' target rest
    cases hp : rest.mapM parsePath with
    | none => simp [hp] at h
    | some ps =>
      simp only [hp, Option.bind_eq_bind, Option.bind_some] at h
      cases verifyBlcNormal bits' (if target == "-" then none else some target) ps <;> simp at h
  · split at h <;> cases h
  · split at h <;> cases h
  · split at h <;> cases h
  · split at h <;> cases h
  · split at h <;> cases h
  · split at h <;> cases h
  · split at h <;> cases h
  · split at h <;> cases h
  · split at h
    · cases h; exact blcWrapVerified ‹_›
    · cases h
  · split at h
    · cases h; exact blcLambdaIWrapVerified ‹_›
    · cases h
  · split at h
    · cases h; exact Limb.BlcVerifyExt.blcEtaVerified ‹_›
    · cases h
  · cases hv : verifyAtomDiv tables tokens with
    | none => simp [hv] at h
    | some res =>
      simp only [hv] at h
      cases h
      exact ⟨res.2.val, res.2.property.1, res.2.property.2⟩

-- Golden compile-time kernel checks across all 31 BLC tags (including > 43-bit terms).
#guard parseBlc "0010" == some (lam (var 0))
#guard parseBlc "0000110" == some (lam (lam (var 1)))
#guard parseBlc "" == none && parseBlc "10" == none && parseBlc "00101" == none
#guard
  let omegaRows : List Row :=
    [(1, some 0, 1), (0, none, 0), (0, some 1, 1), (0, some 1, 2), (2, some 2, 1)]
  let tbl := Batch.prepareTable omegaRows
  let tables : Array Batch.Table := #[tbl]
  let omegaBlc := "010001101000011010"
  let wideBlc := "0000000000000000000000000000010001101000011010" -- 46-bit: λ^{14}. Ω
  let p18 := "000000000000000000000000000000000000" -- 18 outer lambdas (36 bits)
  let norm46 := p18 ++ "0100100010" -- 46-bit: λ^{18}. (λx. x) (λy. y)
  let nf40 := p18 ++ "0010"
  let rec46 := "0000000000000000000001000001110110000001110110" -- 46-bit: λ^{10}. (λx y. x x)^2
  let rate44 := "00000000000001000110000111010000110000111010" -- 44-bit: λ^6. (λx. x (λy. x y))^2
  let unitary41 := "01000110100001100001011100011001100111010" -- 41-bit: LID 154798569
  let nested40 := "0100011010000110000111000011100111000110" -- 40-bit: LID 31818537
  let interRows : List Limb.Theory.Intersections.Row :=
    [(1, [0], 1), (0, [], 0), (0, [1], 1), (0, [1], 2), (2, [2], 1)]
  let badInterRows : List Limb.Theory.Intersections.Row := [(0, [0], 1), (1, [0], 1)]
  let scheme48 := "010100000101110110011010000001011101100110100010" -- 48-bit: (λx y. x x (y y))^2 I
  let schemePhase : Option Limb.Theory.Schemes.Phase :=
    parseSchemePhase "aallaav1v1av0v0llaav1v1av0v0v0" "r0,r" "r" "av0v0"
  let schemeOk := match parseSchemeTerm "lv0", schemePhase with
    | some w, some ph =>
      (verifyBlcScheme scheme48 true [] [] [] w ph []).isSome &&
      (verifyBlcScheme norm46 true [] [] [] w ph []).isNone
    | _, _ => false
  let lamXOmega := "000110" ++ omegaBlc -- λx. x Ω (required right child `r01` = Ω)
  let lamIOmega := "010010" ++ omegaBlc -- (λx. x) Ω (lambda-I, subterm at `r1` = Ω)
  -- B / BN / BH / BR / BP / BA / BS / BU / BNR / BI
  verifyBlcTable omegaBlc 0 tbl [] && verifyBlcTable wideBlc 0 tbl [] &&
  verifyBlc omegaBlc 0 none 1 [] && !verifyBlcTable "0010" 0 tbl [] &&
  !verifyBlcTable "01000010010001101000011010" 0 tbl [] && !verifyBlc "0010" 0 none 1 [] &&
  verifyBlcNormal norm46 (some nf40) [List.replicate 18 false] &&
  verifyBlcNormal norm46 none [List.replicate 18 false] &&
  !verifyBlcNormal norm46 (some norm46) [List.replicate 18 false] &&
  !verifyBlcNormal omegaBlc none [[]] &&
  (verifyBlcRoute wideBlc true 0 [[]] (List.replicate 14 false) []).isSome &&
  (verifyBlcRoute norm46 true 0 [[]] (List.replicate 18 false) []).isNone &&
  (verifyBlcRoute rec46 false 0 [[]] (List.replicate 10 false) []).isSome &&
  (verifyBlcRoute norm46 false 0 [[]] (List.replicate 18 false) []).isNone &&
  (verifyBlcPattern wideBlc #[] true (List.replicate 14 1) [] [0]).isSome &&
  (verifyBlcPattern norm46 #[] true (List.replicate 18 1) [] [0]).isNone &&
  (verifyBlcRate rate44 [] 6 0 0 1 0).isSome && (verifyBlcRate norm46 [] 18 0 0 1 0).isNone &&
  schemeOk &&
  (verifyBlcUnitary unitary41 [[]] 0 0).isSome && (verifyBlcUnitary norm46 [[]] 0 0).isNone &&
  (verifyBlcNestedRate nested40 [[]] 0 0 0 1 0).isSome && (verifyBlcNestedRate norm46 [[]] 0 0 0 1 0).isNone &&
  verifyBlcInter omegaBlc interRows [] && verifyBlcInter wideBlc interRows [] &&
  !verifyBlcInter "0010" interRows [] && !verifyBlcInter omegaBlc badInterRows [] &&
  -- v1.1.0 tags: BT, BE, BLI (C + L), BCTL, BRy, BW (including nested BW rejection)
  verifyBlcLine tables ("BT H 0100010110101000000111001110000101111011010 1".splitOn " ") ==
    some (.normal "0100010110101000000111001110000101111011010") &&
  verifyBlcLine tables ("BT H 010001101000011010 0".splitOn " ") == none &&
  verifyBlcLine tables ("BE pre 0100011010000110000101100000011100111010110 1".splitOn " ") ==
    some (.normal "0100011010000110000101100000011100111010110") &&
  verifyBlcLine tables ("BE pre 010001101000011010 1".splitOn " ") == none &&
  verifyBlcLine tables ("BLI C 0100011010000110010110000000011110011101010 r r lllav2av1v0 r00,r0,r lllav2av1v0 r r r".splitOn " ") ==
    some (.divergent "0100011010000110010110000000011110011101010") &&
  verifyBlcLine tables ("BCTL 0100011010000110000110000101100000111110110 - - 1 1 3 1 6000".splitOn " ") ==
    some (.divergent "0100011010000110000110000101100000111110110") &&
  verifyBlcLine tables ("BRy L 0100011010000101100001011100011001110100010 r 0 0".splitOn " ") ==
    some (.divergent "0100011010000101100001011100011001110100010") &&
  verifyBlcLine tables (s!"BW {lamXOmega} - r01 B {omegaBlc} 0 0".splitOn " ") ==
    some (.divergent lamXOmega) &&
  verifyBlcLine tables (s!"BW 00{omegaBlc} - 0 B {omegaBlc} 0 -1".splitOn " ") ==
    some (.divergent ("00" ++ omegaBlc)) &&
  verifyBlcLine tables (s!"BW 0000{omegaBlc} - 0 BW 00{omegaBlc} - 0 B {omegaBlc} 0 -1".splitOn " ") == none &&
  verifyBlcLine tables (s!"BLI L {lamIOmega} - r1 0 B {omegaBlc} 0 0".splitOn " ") ==
    some (.divergent lamIOmega) &&
  verifyBlcLine tables (s!"BLI L 01000010010001101000011010 - r1 0 B {omegaBlc} 0 0".splitOn " ") == none &&
  -- v1.2.0 tags via BlcVerifyExt: BIP, BHR, BWM, BExp, BEndo + BW wrapping BHR
  verifyBlcLine tables ("BIP 01000101101010000110011000000001111100110110 79458 35698 2087".splitOn " ") ==
    some (.divergent "01000101101010000110011000000001111100110110") &&
  verifyBlcLine tables ("BHR 010001101000011000010111000000111001111010110 2 18 0:1:18,16.0".splitOn " ") ==
    some (.divergent "010001101000011000010111000000111001111010110") &&
  verifyBlcLine tables ("BW 00010001101000011000010111000000111001111010110 - 0 BHR 010001101000011000010111000000111001111010110 2 18 0:1:18,16.0".splitOn " ") ==
    some (.divergent "00010001101000011000010111000000111001111010110") &&
  verifyBlcLine tables ("BWM FC 01000101101010000110000001111001100111000110 L 1 1 2".splitOn " ") ==
    some (.divergent "01000101101010000110000001111001100111000110") &&
  verifyBlcLine tables ("BExp 01000110100001100110000001100001011110101110 7".splitOn " ") ==
    some (.normal "01000110100001100110000001100001011110101110") &&
  verifyBlcLine tables ("BExp 010001101000011010 7".splitOn " ") == none &&
  verifyBlcLine tables ("BEndo 0001000111010000111010 8 N S A R 1 1 R 3 1 R 3 3 L 0111010 1 1 L 01000111010000111010 0 15 nb 1 nb 2 nb 3 nb 4 nb 5 ss 1 3 1 1 ss 1 4 3 1 sr 3 sg 4 5 3 1 3 3 as 1 2 al 6 2 1 a 1 v 1 v 0 sc 6 2 1 as 1 1 al 7 1 1 a 1 s 1 l 6 s 1 l 6 nl 7 1 1 7 l 7".splitOn " ") ==
    some (.normal "0001000111010000111010") &&
  verifyBlcLine tables ("BEndo 010001101000011010 2 N S 1 nb 1 1 l 1".splitOn " ") == none &&
  verifyBlcLine tables ("BBL IF 01000101101010000110000001111001111001111000110 1 1 2".splitOn " ") ==
    some (.divergent "01000101101010000110000001111001111001111000110") &&
  verifyBlcLine tables ("BW 0001000101101010000110000001111001111001111000110 - 0 BBL IF 01000101101010000110000001111001111001111000110 1 1 2".splitOn " ") ==
    some (.divergent "0001000101101010000110000001111001111001111000110") &&
  verifyBlcLine tables ("BDem 0100010110100110100000011100111001011100011010 10000".splitOn " ") ==
    some (.normal "0100010110100110100000011100111001011100011010") &&
  verifyBlcLine tables ("BDem 010001101000011010 1000".splitOn " ") == none &&
  verifyBlcLine tables ("BPT 01000110100001100001110000001111100111001111010 0 - 4 - 0000424244044042222444444".splitOn " ") ==
    some (.divergent "01000110100001100001110000001111100111001111010") &&
  verifyBlcLine tables ("BCL S1 010001101000010101100000101000000101101101110 0 0 1 0 1 0 4 5 00000101101101110 00010101100000101000000101101101110 0010 010001010110000010100000010110110111010 01011000001010 00000101101101110 110".splitOn " ") ==
    some (.divergent "010001101000010101100000101000000101101101110") &&
  verifyBlcLine tables ("BW 00010001101000010101100000101000000101101101110 - 0 BCL S1 010001101000010101100000101000000101101101110 0 0 1 0 1 0 4 5 00000101101101110 00010101100000101000000101101101110 0010 010001010110000010100000010110110111010 01011000001010 00000101101101110 110".splitOn " ") ==
    some (.divergent "00010001101000010101100000101000000101101101110") &&
  verifyBlcLine tables ("BSF 010001101000010110000001110011101010 1 10 v0,0>0,L*:1,@2:0,3>3,!*:4,5>5 a,l6,a,I5,a,v,T*,l3,l0,a,v,a,v,v,v,l5,a,a,I5,v,l5,T*,l3,a,I0,v,a,I0,v,v,v".splitOn " ") ==
    some (.normal "010001101000010110000001110011101010") &&
  verifyBlcLine tables ("BSF 010001101000011010 0 8 o,v0,1>1,!*:2 a,l0,a,v,v,l0,a,v,v".splitOn " ") == none &&
  -- v1.2.1 tags: BKP, BCL S4C/D/E, BEta, BEndo v4 ClsUnion
  verifyBlcLine tables ("BKP 010001100011000010110100001011011000000111011110 1 0001011011000000111011110 1 w 0 1 0 c 0000010110100001011011000000111011110 1 s w 0 1 0 c 0000010110100001011011000000111011110 c 0000010110100001011011000000111011110 1 s c 0000010110100001011011000000111011110 0 0 12 UW B UW B IH 0 B B B B B B IH 0 W 1 B 0 0 c 00010110100001011011000000111011110 1 s w 0 1 0 c 0000010110100001011011000000111011110 3 B AL 0 1 0 0 B 1 1 0".splitOn " ") ==
    some (.divergent "010001100011000010110100001011011000000111011110") &&
  verifyBlcLine tables ("BCL S4C 0100011000110000101100110100001100101101100010 1 2 1 1 3 34 1 1 4 1 4 59 1 1 000101100110100001100101101100010 00000101100110100001100101101100010 0010 00011001011000100010 0001100101101100010".splitOn " ") ==
    some (.divergent "0100011000110000101100110100001100101101100010") &&
  verifyBlcLine tables ("BCL S4D 010001101000011000010101011000110001110001010 1 1 2 2 1 5 2 9 00011000010101011000110001110001010 0010 00010101011000110001110001010".splitOn " ") ==
    some (.divergent "010001101000011000010101011000110001110001010") &&
  verifyBlcLine tables ("BCL S4E 010001011000001010000101101000010110011011010 1 1 1 1 3 3 1 1 000101101000010110011011010 000010 0010 00010110011011010".splitOn " ") ==
    some (.divergent "010001011000001010000101101000010110011011010") &&
  verifyBlcLine tables ("BEta 0100011010000001011100001111001011110001101010 0 BA 0100011010000110000111001011100011010 r 0 0 0 2 1".splitOn " ") ==
    some (.divergent "0100011010000001011100001111001011110001101010") &&
  verifyBlcLine tables ("BEta 0010 0 BA 0100011010000110000111001011100011010 r 0 0 0 2 1".splitOn " ") == none &&
  verifyBlcLine tables ("BEndo 0100010101101010100001100001100000011100111010 8 N S L 01010110101010 0 L 01100001100000011100111010 0 L 01100000011100111010 0 I 3 I 4 | 0 6 25 an 0 al 4 0 0 a 0 v 0 n 0 al 4 4 0 a 0 v 0 n 0 al 3 4 0 a 0 v 0 l 4 al 3 3 0 a 0 v 0 l 4 ul 7 0 6 ai 0 4 6 al 3 0 6 a 6 v 0 l 4 ur 7 0 6 sr 0 at 6 4 4 0 0 0 al 3 6 0 a 0 v 0 l 4 aur 3 7 7 0 6 6 0 sr 7 at 5 3 3 0 7 7 ai 0 3 5 al 2 3 7 a 7 a 5 a 0 v 0 v 0 v 0 v 0 nb 0 as 1 0 al 4 1 1 a 1 v 0 n 0 sr 1 at 6 4 1 1 1 1 nb 1 nl 6 1 1 nu 7 0 6 7 a 7 l 2 l 3".splitOn " ") ==
    some (.normal "0100010101101010100001100001100000011100111010")

/-- Streaming auditor for all 33 BLC certificate tags. Enforces distinct BLC bitstrings
(using O(1)-RAM strict `prev < bits` when `sorted = true`, or a HashMap otherwise). -/
def auditBlc (stream : IO.FS.Stream) (expected := 0) (sorted := false) : IO Unit := do
  let mut tables : Array Batch.Table := #[]
  let mut seen : Std.HashMap String Unit := {}
  let mut prev : Option String := none
  let mut count := 0
  let mut normals := 0
  repeat
    let line ← stream.getLine
    if line.isEmpty then break
    let tokens := line.trimAscii.toString.splitOn " "
    match tokens with
    | [""] => continue
    | "T" :: data =>
      let some rs := parseRows data | throw (IO.userError s!"Invalid table line: {line}")
      tables := tables.push (Batch.prepareTable rs)
    | _ =>
      let some verdict := verifyBlcLine tables tokens
        | throw (IO.userError s!"BLC certificate rejected: {line}")
      let (bits, isNorm) := match verdict with
        | .normal b => (b, true)
        | .divergent b => (b, false)
      if sorted then
        if let some p := prev then
          unless p < bits do
            throw (IO.userError s!"Unsorted or duplicate BLC certificate: {bits} after {p}")
        prev := some bits
      else
        if seen.contains bits then
          throw (IO.userError s!"Duplicate BLC certificate: {bits}")
        seen := seen.insert bits ()
      count := count + 1
      if isNorm then normals := normals + 1
  if expected > 0 then
    unless count == expected do
      throw (IO.userError s!"Unexpected BLC cert count {count} != {expected}")
  if normals == 0 then
    IO.println s!"Lean 4.37.0 verified: {count} non-normalizing BLC terms"
  else
    IO.println s!"Lean 4.37.0 verified: {count} BLC certificates ({normals} normal, {count - normals} divergent)"

end Limb.BlcVerify

/-- Standalone entry point for streaming BLC certificate auditing. -/
def blcMain (args : List String) : IO Unit := do
  let sorted := args.contains "--sorted"
  let pos := args.filter (· != "--sorted")
  match pos with
  | [path] => Limb.BlcVerify.auditBlc (← Limb.Verify.openStream path) 0 sorted
  | [path, total] =>
    let some expected := total.toNat? | throw (IO.userError total)
    Limb.BlcVerify.auditBlc (← Limb.Verify.openStream path) expected sorted
  | _ => throw (IO.userError "Usage: blc_verify <cert-file|-> [expected] [--sorted]")
