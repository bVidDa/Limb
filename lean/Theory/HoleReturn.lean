import Theory.LambdaI
import Theory.Closures
import Verify
import Std.Data.HashMap
/-! Universal Strong-CBV CEK `HoleReturn` Divergence Verifier (`BHR`). Soundness via `LambdaI.lambdaI_no_chain`. -/
namespace Limb.Theory.HoleReturn
open Limb.Trap Limb.Trap.Term Limb.Theory.LambdaI Limb.Theory.Closures
local instance : Inhabited Term := ⟨var 0⟩
def HOLE_ID : UInt32 := 0xFFFFFFFF
def RIGID_ID : UInt32 := 0xFFFFFFFE
def ARG : UInt32 := 0xFFFFFFFF

inductive CVal where
  | hole | rigid (id : UInt32) | c0 (eid : UInt32) | c1 (eid : UInt32) (a : CVal)
  | c2 (eid : UInt32) (a b : CVal) | c3 (eid : UInt32) (a b c : CVal) | cN (eid : UInt32) (env : Array CVal)
  deriving Inhabited
inductive Op where
  | var (slot : UInt32) | lam (body : UInt32) (m : Array UInt32)
  | app (f : UInt32) (fm : Array UInt32) (a : UInt32) (am : Array UInt32)
  deriving Inhabited
abbrev Prog := Array Op
inductive Frame where | arg (clo : CVal) | appL (fn : CVal) deriving Inhabited
inductive PreState where | apply (x y : CVal) (stk : Array Frame) | val (v : CVal)
inductive PreStep where | beta (n : Nat) | wrapRigid | pickArg | enterLam

@[inline] def valId : CVal → UInt32
  | .hole => HOLE_ID | .rigid _ => RIGID_ID | .c0 id | .c1 id _ | .c2 id _ _ | .c3 id _ _ _ | .cN id _ => id
@[inline] def getSlot (v : CVal) (s : UInt32) : CVal := match v with
  | .c1 _ a => a | .c2 _ a b => if s == 0 then a else b
  | .c3 _ a b c => if s == 0 then a else if s == 1 then b else c | .cN _ env => env[s.toNat]! | _ => .hole
@[inline] def mkVal (e : UInt32) (m : Array UInt32) (f : UInt32 → CVal) : CVal := match m.size with
  | 0 => .c0 e | 1 => .c1 e (f m[0]!) | 2 => .c2 e (f m[0]!) (f m[1]!)
  | 3 => .c3 e (f m[0]!) (f m[1]!) (f m[2]!) | _ => .cN e (m.map f)
@[inline] def getApplySlot (parent arg : CVal) (m : UInt32) : CVal := if m == ARG then arg else getSlot parent m
@[inline] def evalImm (prog : Prog) (e : UInt32) (parent : CVal) (m : Array UInt32) : Option CVal :=
  if h : e.toNat < prog.size then match prog[e.toNat] with
    | .var slot => some (getSlot parent m[slot.toNat]!) | .lam .. => some (mkVal e m (getSlot parent)) | .app .. => none
  else none

/-- Hot-path CBV CEK unwind with `evalImm` Var/Lam inlining. -/
def unwind (prog : Prog) : Nat → CVal → Array Frame → Option PreState
  | 0, _, _ => none
  | r + 1, cur, stk =>
    let ret (v : CVal) : Option PreState := if hs : stk.size > 0 then match stk[stk.size - 1] with
      | .appL fn => some (.apply fn v stk.pop) | .arg ac => unwind prog r ac (stk.pop.push (.appL v)) else some (.val v)
    let eid := valId cur
    if h : eid.toNat < prog.size then match prog[eid.toNat] with
      | .var slot => ret (getSlot cur slot) | .lam .. => ret cur
      | .app f fm a am => match evalImm prog f cur fm with
        | some vf => match evalImm prog a cur am with
          | some va => some (.apply vf va stk) | none => unwind prog r (mkVal a am (getSlot cur)) (stk.push (.appL vf))
        | none => unwind prog r (mkVal f fm (getSlot cur)) (stk.push (.arg (mkVal a am (getSlot cur))))
    else match cur with | .rigid _ => ret cur | _ => none

@[inline] def returnVal (prog : Prog) (ufuel : Nat) (val : CVal) (stk : Array Frame) : Option PreState :=
  if hs : stk.size > 0 then match stk[stk.size - 1] with
    | .appL fn => some (.apply fn val stk.pop) | .arg ac => unwind prog ufuel ac (stk.pop.push (.appL val))
  else some (.val val)
@[inline] def stepBeta1 (prog : Prog) (ufuel : Nat) (x y : CVal) (stk : Array Frame) : Option PreState :=
  let eid := valId x
  if h : eid.toNat < prog.size then match prog[eid.toNat] with
    | .lam body m => if hb : body.toNat < prog.size then match prog[body.toNat] with
        | .var slot => returnVal prog ufuel (getApplySlot x y m[slot.toNat]!) stk
        | .lam .. => returnVal prog ufuel (mkVal body m (getApplySlot x y)) stk
        | .app .. => unwind prog ufuel (mkVal body m (getApplySlot x y)) stk else none | _ => none else none
/-- Hot-path tail-recursive CBV beta stepper with Var/Lam body inlining. -/
def runBetas (prog : Prog) (ufuel : Nat) : Nat → CVal → CVal → Array Frame → Option (CVal × CVal × Array Frame)
  | 0, x, y, stk => some (x, y, stk)
  | r + 1, x, y, stk => match stepBeta1 prog ufuel x y stk with | some (.apply nx ny nstk) => runBetas prog ufuel r nx ny nstk | _ => none
def runPreStep (prog : Prog) (ufuel rc : Nat) (st : PreState) : PreStep → Option (Nat × PreState)
  | .beta 0 => some (rc, st)
  | .beta (n + 1) => match st with | .apply x y stk => (match runBetas prog ufuel n x y stk with | some (x1, y1, stk1) => (stepBeta1 prog ufuel x1 y1 stk1).map (rc, ·) | none => none) | .val _ => none
  | .wrapRigid => match st with | .apply (.rigid _) _ stk => if rc < 0x10000000 then (unwind prog ufuel (.rigid rc.toUInt32) stk).map (rc + 1, ·) else none | _ => none
  | .pickArg => match st with | .apply _ y _ => (unwind prog ufuel y #[]).map (rc, ·) | .val _ => none
  | .enterLam => match st with
    | .val v => let eid := valId v
      if h : eid.toNat < prog.size ∧ rc < 0x10000000 then match prog[eid.toNat] with
        | .lam body m => (unwind prog ufuel (mkVal body m (getApplySlot v (.rigid rc.toUInt32))) #[]).map (rc + 1, ·) | _ => none else none
    | .apply _ _ _ => none
def runPre (prog : Prog) (ufuel : Nat) : List PreStep → Nat → PreState → Option (Nat × PreState)
  | [], rc, st => some (rc, st) | s :: ss, rc, st => match runPreStep prog ufuel rc st s with | some (rc', st') => runPre prog ufuel ss rc' st' | none => none

-- Post-order Term Compiler & Well-Formedness Checker
structure CompiledProg where
  prog : Prog
  asts : Array Term
  fvs : Array (Array Nat)
  root : UInt32
private def mergeSorted (a b : Array Nat) : Array Nat := go a.toList b.toList #[] where
  go : List Nat → List Nat → Array Nat → Array Nat
    | [], bs, acc => acc ++ bs.toArray | as, [], acc => acc ++ as.toArray
    | x :: xs, y :: ys, acc => if x < y then go xs (y :: ys) (acc.push x) else if y < x then go (x :: xs) ys (acc.push y) else go xs ys (acc.push x)
private def findPos (fv : Array Nat) (v : Nat) : UInt32 := match fv.findIdx? (· == v) with | some i => i.toUInt32 | none => 0
private def compileRec (t : Term) (asts : Array Term) (fvs : Array (Array Nat)) (ops : Prog) : UInt32 × Array Term × Array (Array Nat) × Prog := match t with
  | .var v => (ops.size.toUInt32, asts.push t, fvs.push #[v], ops.push (.var 0))
  | .lam b => let (bi, asts, fvs, ops) := compileRec b asts fvs ops; let bfv := fvs[bi.toNat]!
    let fv := bfv.filterMap fun v => if v == 0 then none else some (v - 1)
    (ops.size.toUInt32, asts.push t, fvs.push fv, ops.push (.lam bi (bfv.map fun v => if v == 0 then ARG else findPos fv (v - 1))))
  | .app f a => let (fi, asts, fvs, ops) := compileRec f asts fvs ops; let (ai, asts, fvs, ops) := compileRec a asts fvs ops
    let ffv := fvs[fi.toNat]!; let afv := fvs[ai.toNat]!; let fv := mergeSorted ffv afv
    (ops.size.toUInt32, asts.push t, fvs.push fv, ops.push (.app fi (ffv.map (findPos fv)) ai (afv.map (findPos fv))))
def compileTerm (t : Term) : CompiledProg := let (root, asts, fvs, prog) := compileRec t #[] #[] #[]; { prog, asts, fvs, root }

private def allIdx (n : Nat) (p : (i : Nat) → i < n → Bool) : Bool := go 0 where
  go (i : Nat) : Bool := if h : i < n then p i h && go (i + 1) else true
  termination_by n - i
private theorem allIdx_sound {n : Nat} {p : (i : Nat) → i < n → Bool} (h : allIdx n p = true) : ∀ i (hi : i < n), p i hi = true := by
  have aux : ∀ k, allIdx.go n p k = true → ∀ i (hi : i < n), k ≤ i → p i hi = true := by
    intro k; induction k using (WellFounded.induction (measure (fun k => n - k)).wf) with
    | h k ih => intro hg i hi hle; unfold allIdx.go at hg; have hk : k < n := Nat.lt_of_le_of_lt hle hi
                simp only [hk, ↓reduceDIte, Bool.and_eq_true] at hg
                exact if heq : i = k then heq ▸ hg.1 else ih (k + 1) (by show n - (k + 1) < n - k; omega) hg.2 i hi (by omega)
  exact fun i hi => aux 0 h i hi (Nat.zero_le i)
def checkStrictSorted (a : Array Nat) : Bool := allIdx a.size fun i _ => if h : i + 1 < a.size then decide (a[i] < a[i + 1]) else true
def checkWfProg (cp : CompiledProg) (t0 : Term) : Bool :=
  decide (cp.prog.size < 0xFFFFFFFE) &&
  (if hr : cp.root.toNat < cp.prog.size then decide (cp.asts[cp.root.toNat]! = t0) && decide (cp.fvs[cp.root.toNat]!.size = 0) else false) &&
  allIdx cp.prog.size fun e _ => let fv := cp.fvs[e]!; let ast := cp.asts[e]!
    checkStrictSorted fv && match cp.prog[e] with
    | .var slot => match ast with | .var v => if hs : slot.toNat < fv.size then decide (fv[slot.toNat] = v) else false | _ => false
    | .lam body m => if hb : body.toNat < cp.prog.size then let bfv := cp.fvs[body.toNat]!
        decide (ast = .lam cp.asts[body.toNat]!) && decide (m.size = bfv.size) &&
        allIdx bfv.size fun i _ => let v := bfv[i]; let s := m[i]!
          if v == 0 then s == ARG else s != ARG && (if hm : s.toNat < fv.size then decide (fv[s.toNat] = v - 1) else false) else false
    | .app f fm a am => if hfa : f.toNat < cp.prog.size ∧ a.toNat < cp.prog.size then let ffv := cp.fvs[f.toNat]!; let afv := cp.fvs[a.toNat]!
        decide (ast = .app cp.asts[f.toNat]! cp.asts[a.toNat]!) && decide (fm.size = ffv.size) && decide (am.size = afv.size) &&
        allIdx ffv.size (fun i _ => let s := fm[i]!; if hm : s.toNat < fv.size then decide (fv[s.toNat] = ffv[i]) else false) &&
        allIdx afv.size (fun i _ => let s := am[i]!; if hm : s.toNat < fv.size then decide (fv[s.toNat] = afv[i]) else false) else false

private structure WfProg (cp : CompiledProg) (t0 : Term) : Prop where
  szLt : cp.prog.size < 0xFFFFFFFE
  rootOk : cp.root.toNat < cp.prog.size ∧ cp.asts[cp.root.toNat]! = t0 ∧ cp.fvs[cp.root.toNat]!.size = 0
  sorted : ∀ e, e < cp.prog.size → checkStrictSorted cp.fvs[e]! = true
  varOk : ∀ e (he : e < cp.prog.size) slot, cp.prog[e] = .var slot → ∃ v, cp.asts[e]! = .var v ∧ ∃ _ : slot.toNat < cp.fvs[e]!.size, cp.fvs[e]![slot.toNat] = v
  lamOk : ∀ e (he : e < cp.prog.size) body m, cp.prog[e] = .lam body m → body.toNat < cp.prog.size ∧ cp.asts[e]! = .lam cp.asts[body.toNat]! ∧ m.size = cp.fvs[body.toNat]!.size ∧
      ∀ i (hi : i < cp.fvs[body.toNat]!.size), let v := cp.fvs[body.toNat]![i]; let s := m[i]!; (v = 0 ∧ s = ARG) ∨ (v > 0 ∧ s ≠ ARG ∧ ∃ _ : s.toNat < cp.fvs[e]!.size, cp.fvs[e]![s.toNat] = v - 1)
  appOk : ∀ e (he : e < cp.prog.size) f fm a am, cp.prog[e] = .app f fm a am → f.toNat < cp.prog.size ∧ a.toNat < cp.prog.size ∧ cp.asts[e]! = .app cp.asts[f.toNat]! cp.asts[a.toNat]! ∧
      fm.size = cp.fvs[f.toNat]!.size ∧ am.size = cp.fvs[a.toNat]!.size ∧
      (∀ i (hi : i < cp.fvs[f.toNat]!.size), ∃ _ : fm[i]!.toNat < cp.fvs[e]!.size, cp.fvs[e]![fm[i]!.toNat] = cp.fvs[f.toNat]![i]) ∧
      (∀ i (hi : i < cp.fvs[a.toNat]!.size), ∃ _ : am[i]!.toNat < cp.fvs[e]!.size, cp.fvs[e]![am[i]!.toNat] = cp.fvs[a.toNat]![i])

private theorem checkWfProg_sound {cp t0} (h : checkWfProg cp t0 = true) : WfProg cp t0 := by
  simp only [checkWfProg, Bool.and_eq_true, decide_eq_true_eq] at h; obtain ⟨⟨hsz, hroot⟩, hall⟩ := h; split at hroot
  · rename_i hr; simp only [Bool.and_eq_true, decide_eq_true_eq] at hroot; have hall' := allIdx_sound hall
    refine ⟨hsz, ⟨hr, hroot.1, hroot.2⟩, fun e he => (Bool.and_eq_true_iff.mp (hall' e he)).1, ?_, ?_, ?_⟩
    · intro e he slot hp; have hop := (Bool.and_eq_true_iff.mp (hall' e he)).2; simp only [hp] at hop
      cases hast : cp.asts[e]! with
      | var v => simp only [hast] at hop; split at hop <;> first | exact ⟨v, rfl, ‹_›, of_decide_eq_true hop⟩ | cases hop
      | _ => simp [hast] at hop
    · intro e he body m hp; have hop := (Bool.and_eq_true_iff.mp (hall' e he)).2; simp only [hp] at hop; split at hop
      · rename_i hb; simp only [Bool.and_eq_true, decide_eq_true_eq] at hop; refine ⟨hb, hop.1.1, hop.1.2, fun i hi => ?_⟩
        have h1 := allIdx_sound hop.2 i hi; by_cases hv0 : cp.fvs[body.toNat]![i] = 0
        · simp only [hv0, beq_self_eq_true, ↓reduceIte, beq_iff_eq] at h1; exact .inl ⟨hv0, h1⟩
        · simp only [beq_false_of_ne hv0, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, bne_iff_ne] at h1
          have h2 := h1.2; split at h2 <;> first | exact .inr ⟨by omega, h1.1, ‹_›, of_decide_eq_true h2⟩ | cases h2
      · cases hop
    · intro e he f fm a am hp; have hop := (Bool.and_eq_true_iff.mp (hall' e he)).2; simp only [hp] at hop; split at hop
      · rename_i hfa; simp only [Bool.and_eq_true, decide_eq_true_eq] at hop; obtain ⟨⟨⟨⟨hast, hfm⟩, ham⟩, hfi⟩, hai⟩ := hop
        refine ⟨hfa.1, hfa.2, hast, hfm, ham, fun i hi => ?_, fun i hi => ?_⟩
        · have h1 := allIdx_sound hfi i hi; split at h1 <;> first | exact ⟨‹_›, of_decide_eq_true h1⟩ | cases h1
        · have h1 := allIdx_sound hai i hi; split at h1 <;> first | exact ⟨‹_›, of_decide_eq_true h1⟩ | cases h1
      · cases hop
  · cases hroot

-- Semantics: `Covers`, Simulation of `unwind` / `stepBeta1` / `runBetas` / `runPre`
def CVal.isClo : CVal → Bool | .hole | .rigid _ => false | _ => true
def CVal.slots : CVal → Array CVal | .hole | .rigid _ | .c0 _ => #[] | .c1 _ a => #[a] | .c2 _ a b => #[a, b] | .c3 _ a b c => #[a, b, c] | .cN _ env => env
def lookupSlot : List Nat → List Term → Nat → Term | k :: ks, t :: ts, v => if k == v then t else lookupSlot ks ts v | _, _, _ => var 0
private theorem hole_not_lt {n : Nat} (h : n < 0xFFFFFFFE) : ¬ HOLE_ID.toNat < n := by change ¬ 0xFFFFFFFF < n; omega
private theorem rigid_not_lt {n : Nat} (h : n < 0xFFFFFFFE) : ¬ RIGID_ID.toNat < n := by change ¬ 0xFFFFFFFE < n; omega
private theorem strictSorted_lt {a : Array Nat} (h : checkStrictSorted a = true) : ∀ i j (hi : i < a.size) (hj : j < a.size), i < j → a[i] < a[j] := by
  have hstep := allIdx_sound h; intro i j hi hj hlt; induction j with
  | zero => omega | succ j ih => have hj' : j < a.size := by omega
                                 have h1 := hstep j hj'; simp only [hj, ↓reduceDIte, decide_eq_true_eq] at h1
                                 exact if heq : i = j then heq ▸ h1 else Nat.lt_trans (ih hj' (by omega)) h1
private theorem lookupSlot_list : ∀ (ks : List Nat) (ts : List Term) (i : Nat) (h1 : i < ks.length) (h2 : ts.length = ks.length),
    (∀ a b (ha : a < ks.length) (hb : b < ks.length), a < b → ks[a] < ks[b]) → lookupSlot ks ts ks[i] = ts[i]'(h2 ▸ h1)
  | [], _, _, h1, _, _ => by simp at h1 | _ :: _, [], _, _, h2, _ => by simp at h2 | _ :: _, _ :: _, 0, _, _, _ => by simp [lookupSlot]
  | k :: ks, _ :: ts, i + 1, h1, h2, hlt => by
    have hne : k ≠ ks[i]'(Nat.lt_of_succ_lt_succ h1) := Nat.ne_of_lt (hlt 0 (i + 1) (Nat.zero_lt_succ _) h1 (Nat.zero_lt_succ _))
    simp only [List.getElem_cons_succ, lookupSlot, beq_false_of_ne hne, Bool.false_eq_true, ↓reduceIte]
    exact lookupSlot_list ks ts i (Nat.lt_of_succ_lt_succ h1) (Nat.succ.inj h2) (fun a b ha hb hab => hlt (a+1) (b+1) (Nat.succ_lt_succ ha) (Nat.succ_lt_succ hb) (Nat.succ_lt_succ hab))
private theorem lookupSlot_get {fv : Array Nat} {ts : Array Term} (hs : checkStrictSorted fv = true)
    (hsz : ts.size = fv.size) (i : Nat) (hi : i < fv.size) : lookupSlot fv.toList ts.toList fv[i] = ts[i]'(hsz ▸ hi) :=
  lookupSlot_list fv.toList ts.toList i hi (by simpa using hsz) (strictSorted_lt hs)
private theorem getSlot_eq {v : CVal} {s : UInt32} (hclo : v.isClo = true) (hs : s.toNat < v.slots.size) : getSlot v s = v.slots[s.toNat] := by
  cases v with
  | hole | rigid _ => simp [CVal.isClo] at hclo | c0 _ => simp [CVal.slots] at hs
  | c1 _ _ => simp only [CVal.slots] at hs; simp [getSlot, CVal.slots, show s.toNat = 0 by simp at hs; omega]
  | c2 _ _ _ => simp only [CVal.slots] at hs; by_cases h0 : s = 0
                · subst h0; simp [getSlot, CVal.slots]
                · simp [getSlot, CVal.slots, beq_false_of_ne h0, show s.toNat = 1 by simp at hs; have : s.toNat ≠ 0 := fun h => h0 (UInt32.toNat_inj.mp h); omega]
  | c3 _ _ _ _ => simp only [CVal.slots] at hs; by_cases h0 : s = 0
                  · subst h0; simp [getSlot, CVal.slots]
                  · by_cases h1 : s = 1
                    · subst h1; simp [getSlot, CVal.slots]
                    · simp [getSlot, CVal.slots, beq_false_of_ne h0, beq_false_of_ne h1, show s.toNat = 2 by simp at hs; have : s.toNat ≠ 0 := fun h => h0 (UInt32.toNat_inj.mp h); have : s.toNat ≠ 1 := fun h => h1 (UInt32.toNat_inj.mp h); omega]
  | cN _ env => simp only [CVal.slots] at hs; simp [getSlot, CVal.slots, getElem!_pos env s.toNat hs]
private theorem mkVal_props (e : UInt32) (m : Array UInt32) (f : UInt32 → CVal) :
    (mkVal e m f).isClo = true ∧ valId (mkVal e m f) = e ∧ (mkVal e m f).slots = m.map f := by
  rcases m with ⟨ms⟩; match ms with | [] | [_] | [_, _] | [_, _, _] | _ :: _ :: _ :: _ :: _ => simp [mkVal, CVal.isClo, valId, CVal.slots]
private def termSize : Term → Nat | .var _ => 1 | .lam b => 1 + termSize b | .app f a => 1 + termSize f + termSize a
private theorem wfProg_coincide {cp t0} (hwf : WfProg cp t0) :
    ∀ m e, e < cp.prog.size → termSize cp.asts[e]! ≤ m → ∀ ρ₁ ρ₂ : EnvT,
      (∀ i (hi : i < cp.fvs[e]!.size), ρ₁ cp.fvs[e]![i] = ρ₂ cp.fvs[e]![i]) → plug ρ₁ cp.asts[e]! = plug ρ₂ cp.asts[e]! := by
  intro m; induction m with
  | zero => intro e _ hsz; cases h : cp.asts[e]! <;> simp [h, termSize] at hsz
  | succ m ih =>
    intro e he hsz ρ₁ ρ₂ hagr; cases hpe : cp.prog[e] with
    | var slot => obtain ⟨_, hast, hs, hfv⟩ := hwf.varOk e he slot hpe; rw [hast]; simp only [plug]; rw [← hfv]; exact hagr slot.toNat hs
    | lam body m' =>
      obtain ⟨hb, hast, _, hmap⟩ := hwf.lamOk e he body m' hpe; rw [hast] at hsz ⊢; simp only [plug]; congr 1
      apply ih body.toNat hb (by simp [termSize] at hsz; omega) (up ρ₁) (up ρ₂); intro i hi
      rcases hmap i hi with ⟨hv0, _⟩ | ⟨hvpos, _, hm, hfv⟩
      · rw [hv0]; rfl
      · cases hv : cp.fvs[body.toNat]![i] with | zero => omega | succ k => simp only [up, pushT, Function.comp]; rw [← (show cp.fvs[e]![m'[i]!.toNat] = k by simpa [hv] using hfv), hagr _ hm]
    | app f fm a am =>
      obtain ⟨hf, ha, hast, _, _, hfm, ham⟩ := hwf.appOk e he f fm a am hpe; rw [hast] at hsz ⊢; simp only [plug]; congr 1
      · apply ih f.toNat hf (by simp [termSize] at hsz; omega) ρ₁ ρ₂; intro i hi; obtain ⟨hm, hfv⟩ := hfm i hi; rw [← hfv]; exact hagr _ hm
      · apply ih a.toNat ha (by simp [termSize] at hsz; omega) ρ₁ ρ₂; intro i hi; obtain ⟨hm, hfv⟩ := ham i hi; rw [← hfv]; exact hagr _ hm

inductive Covers (cp : CompiledProg) (R : Array Term) : CVal → Term → Prop where
  | hole (t : Term) : Covers cp R .hole t | rigid {id : UInt32} (h : id.toNat < R.size) : Covers cp R (.rigid id) R[id.toNat]
  | clo {c : CVal} (hclo : c.isClo = true) (he : (valId c).toNat < cp.prog.size) (hsz : c.slots.size = cp.fvs[(valId c).toNat]!.size)
      (ts : Array Term) (hts : ts.size = c.slots.size) (hcov : ∀ i (hi : i < c.slots.size), Covers cp R c.slots[i] (ts[i]'(hts ▸ hi))) :
      Covers cp R c (plug (lookupSlot cp.fvs[(valId c).toNat]!.toList ts.toList) cp.asts[(valId c).toNat]!)
private theorem Covers.pushR {cp R newT c t} (h : Covers cp R c t) : Covers cp (R.push newT) c t := by
  induction h with | hole t => exact .hole t | @rigid id hr => rw [← Array.getElem_push_lt hr]; exact .rigid (by simp; omega) | clo hclo he hsz ts hts _ ih => exact .clo hclo he hsz ts hts ih
private theorem covers_push_rigid {cp} {R : Array Term} {rc : Nat} (hRsz : R.size = rc) (hrc : rc < 0x10000000) (t : Term) : Covers cp (R.push t) (.rigid rc.toUInt32) t := by
  have hrcEq : rc.toUInt32.toNat = rc := UInt32.toNat_ofNat_of_lt (by change rc < 4294967296; omega)
  have hlt : rc.toUInt32.toNat < (R.push t).size := by simp [hRsz, hrcEq]
  have hc : Covers cp (R.push t) (.rigid rc.toUInt32) (R.push t)[rc.toUInt32.toNat] := .rigid hlt
  rwa [show (R.push t)[rc.toUInt32.toNat]'hlt = t by simp only [hrcEq.trans hRsz.symm, Array.getElem_push_eq]] at hc
private theorem Covers.liftR {cp t0} (hwf : WfProg cp t0) {R c t} (h : Covers cp R c t) : Covers cp ((R.map (lift 0)).push (var 0)) c (lift 0 t) := by
  induction h with
  | hole t => exact .hole (lift 0 t)
  | @rigid id hr => have hr' : id.toNat < ((R.map (lift 0)).push (var 0)).size := by simp; omega
                    exact (show ((R.map (lift 0)).push (var 0))[id.toNat]'hr' = lift 0 R[id.toNat] by rw [Array.getElem_push_lt (by simpa using hr), Array.getElem_map]) ▸ .rigid hr'
  | @clo c hclo he hsz ts hts _ ih =>
    rw [liftPlug, wfProg_coincide hwf (termSize _) _ he (Nat.le_refl _) _ (lookupSlot cp.fvs[(valId c).toNat]!.toList (ts.map (lift 0)).toList) (fun i hi => by
      simp only [Function.comp]; rw [lookupSlot_get (hwf.sorted _ he) (by omega) i hi, lookupSlot_get (hwf.sorted _ he) (by simp; omega) i hi, Array.getElem_map])]
    exact .clo hclo he hsz (ts.map (lift 0)) (by simpa using hts) (fun i hi => by simpa using ih i hi)

inductive TFrame where | arg (a : Term) | appL (f : Term)
def plugTFrame : TFrame → Term → Term | .arg a, t => app t a | .appL f, t => app f t
def plugTStk : List TFrame → Term → Term | [], t => t | fr :: rest, t => plugTStk rest (plugTFrame fr t)
private theorem plugTStk_beta {stkT : List TFrame} {t u : Term} (h : Beta t u) : Beta (plugTStk stkT t) (plugTStk stkT u) := by
  induction stkT generalizing t u with | nil => exact h | cons fr _ ih => cases fr with | arg _ => exact ih (.left h) | appL _ => exact ih (.right h)
private theorem plugTStk_subterm (stkT : List TFrame) (t : Term) : Subterm t (plugTStk stkT t) := by
  induction stkT generalizing t with | nil => exact .here | cons fr _ ih => cases fr with | arg a => exact (Subterm.left .here).trans (ih (app t a)) | appL f => exact (Subterm.right .here).trans (ih (app f t))
inductive CoversFrame (cp : CompiledProg) (R : Array Term) : Frame → TFrame → Prop where
  | arg {c t} : Covers cp R c t → CoversFrame cp R (.arg c) (.arg t) | appL {c t} : Covers cp R c t → CoversFrame cp R (.appL c) (.appL t)
inductive CoversStkL (cp : CompiledProg) (R : Array Term) : List Frame → List TFrame → Prop where
  | nil : CoversStkL cp R [] [] | cons {f t fs ts} : CoversFrame cp R f t → CoversStkL cp R fs ts → CoversStkL cp R (f :: fs) (t :: ts)
def CoversStk (cp : CompiledProg) (R : Array Term) (stk : Array Frame) (stkT : List TFrame) : Prop := CoversStkL cp R stk.toList.reverse stkT
private theorem CoversStkL.pushR {cp R newT l lT} (h : CoversStkL cp R l lT) : CoversStkL cp (R.push newT) l lT := by
  induction h with | nil => exact .nil | cons hf _ ih => exact .cons (by cases hf with | arg hc => exact .arg hc.pushR | appL hc => exact .appL hc.pushR) ih
private theorem coversStk_push {cp R stk stkT fr frT} (hs : CoversStk cp R stk stkT) (hf : CoversFrame cp R fr frT) : CoversStk cp R (stk.push fr) (frT :: stkT) := by
  unfold CoversStk at hs ⊢; rw [Array.toList_push, List.reverse_append]; exact .cons hf hs
private theorem list_rev_last {α : Type} : ∀ (l : List α) (h : l ≠ []), l.reverse = l[l.length - 1]'(Nat.sub_lt (List.length_pos_iff.mpr h) Nat.zero_lt_one) :: l.dropLast.reverse
  | [], h => absurd rfl h | [_], _ => rfl | _ :: y :: rest, _ => by rw [List.reverse_cons, list_rev_last (y :: rest) (List.cons_ne_nil _ _), List.dropLast_cons_of_ne_nil (List.cons_ne_nil _ _)]; simp
private theorem coversStk_pop {cp R stk stkT} (h : stk.size > 0) (hs : CoversStk cp R stk stkT) : ∃ frT restT, stkT = frT :: restT ∧ CoversFrame cp R stk[stk.size - 1] frT ∧ CoversStk cp R stk.pop restT := by
  unfold CoversStk at hs; rcases stk with ⟨l⟩; have hne : l ≠ [] := fun e => by subst e; simp at h
  rw [show (Array.mk l).toList.reverse = _ from list_rev_last l hne] at hs; cases hs with | cons hf hr => exact ⟨_, _, rfl, hf, hr⟩

private theorem mkVal_covers {cp t0 R} (hwf : WfProg cp t0) {e : UInt32} {m : Array UInt32} (he : e.toNat < cp.prog.size) (hmsz : m.size = cp.fvs[e.toNat]!.size)
    (f : UInt32 → CVal) (g : UInt32 → Term) (hfg : ∀ i (hi : i < m.size), Covers cp R (f m[i]) (g m[i])) (ρ : EnvT) (hρ : ∀ i (hi : i < cp.fvs[e.toNat]!.size), g m[i]! = ρ cp.fvs[e.toNat]![i]) :
    Covers cp R (mkVal e m f) (plug ρ cp.asts[e.toNat]!) := by
  have ⟨hcClo, hcId, hcSlots⟩ := mkVal_props e m f; let ts' := m.map g
  have hcloCov : Covers cp R (mkVal e m f) (plug (lookupSlot cp.fvs[e.toNat]!.toList ts'.toList) cp.asts[e.toNat]!) := by
    simpa [hcId] using Covers.clo (cp := cp) (R := R) (c := mkVal e m f) hcClo (by rw [hcId]; exact he) (by rw [hcId, hcSlots, Array.size_map, hmsz]) ts' (by rw [hcSlots]; simp [ts'])
      (fun i hi => by have hi' : i < m.size := by rw [hcSlots, Array.size_map] at hi; exact hi
                      simp only [hcSlots, Array.getElem_map, ts']; exact hfg i hi')
  rw [wfProg_coincide hwf (termSize _) e.toNat he (Nat.le_refl _) _ ρ (fun i hi => by
    rw [lookupSlot_get (hwf.sorted _ he) (by simp [ts', hmsz]) i hi]; simp only [ts', Array.getElem_map]; rw [← getElem!_pos m i (hmsz ▸ hi)]; exact hρ i hi)] at hcloCov; exact hcloCov
private theorem mkFromParent_covers {cp t0 R} (hwf : WfProg cp t0) {p : CVal} {ts : Array Term} (hclo : p.isClo = true) (hp : (valId p).toNat < cp.prog.size)
    (hsz : p.slots.size = cp.fvs[(valId p).toNat]!.size) (hts : ts.size = p.slots.size) (hcov : ∀ i (hi : i < p.slots.size), Covers cp R p.slots[i] (ts[i]'(hts ▸ hi)))
    {e : UInt32} {m : Array UInt32} (he : e.toNat < cp.prog.size) (hmsz : m.size = cp.fvs[e.toNat]!.size)
    (hmap : ∀ i (hi : i < cp.fvs[e.toNat]!.size), ∃ _ : m[i]!.toNat < cp.fvs[(valId p).toNat]!.size, cp.fvs[(valId p).toNat]![m[i]!.toNat] = cp.fvs[e.toNat]![i]) :
    Covers cp R (mkVal e m (getSlot p)) (plug (lookupSlot cp.fvs[(valId p).toNat]!.toList ts.toList) cp.asts[e.toNat]!) := by
  refine mkVal_covers hwf he hmsz (getSlot p) (fun s => ts[s.toNat]!) (fun i hi => ?_) _ (fun i hi => ?_)
  · obtain ⟨hmi, _⟩ := hmap i (hmsz ▸ hi); rw [getElem!_pos m i hi] at hmi; rw [getSlot_eq hclo (by omega), getElem!_pos ts _ (by omega)]; exact hcov _ (by omega)
  · obtain ⟨hmi, hmv⟩ := hmap i hi; rw [← hmv, lookupSlot_get (hwf.sorted _ hp) (by omega) _ hmi, getElem!_pos ts _ (by omega)]
private theorem mkApply_covers {cp t0 R} (hwf : WfProg cp t0) {x y : CVal} {ts : Array Term} {ty : Term} (hclo : x.isClo = true) (hx : (valId x).toNat < cp.prog.size)
    (hsz : x.slots.size = cp.fvs[(valId x).toNat]!.size) (hts : ts.size = x.slots.size) (hcov : ∀ i (hi : i < x.slots.size), Covers cp R x.slots[i] (ts[i]'(hts ▸ hi))) (hy : Covers cp R y ty)
    {body : UInt32} {m : Array UInt32} (hb : body.toNat < cp.prog.size) (hmsz : m.size = cp.fvs[body.toNat]!.size)
    (hmap : ∀ i (hi : i < cp.fvs[body.toNat]!.size), let v := cp.fvs[body.toNat]![i]; let s := m[i]!; (v = 0 ∧ s = ARG) ∨ (v > 0 ∧ s ≠ ARG ∧ ∃ _ : s.toNat < cp.fvs[(valId x).toNat]!.size, cp.fvs[(valId x).toNat]![s.toNat] = v - 1)) :
    Covers cp R (mkVal body m (getApplySlot x y)) (plug (pushT ty (lookupSlot cp.fvs[(valId x).toNat]!.toList ts.toList)) cp.asts[body.toNat]!) := by
  refine mkVal_covers hwf hb hmsz (getApplySlot x y) (fun s => if s == ARG then ty else ts[s.toNat]!) (fun i hi => ?_) _ (fun i hi => ?_)
  · simp only [getApplySlot]; by_cases harg : m[i] = ARG
    · simp [harg, hy]
    · simp only [beq_false_of_ne harg, Bool.false_eq_true, ↓reduceIte]; rcases hmap i (hmsz ▸ hi) with ⟨_, hA⟩ | ⟨_, _, hmi, _⟩
      · rw [getElem!_pos m i hi] at hA; exact absurd hA harg
      · rw [getElem!_pos m i hi] at hmi; rw [getSlot_eq hclo (by omega), getElem!_pos ts _ (by omega)]; exact hcov _ (by omega)
  · rcases hmap i hi with ⟨hv0, hA⟩ | ⟨hvpos, hneA, hmi, hmv⟩
    · simp [hA, hv0, pushT]
    · cases hv : cp.fvs[body.toNat]![i] with | zero => omega | succ k => simp only [beq_false_of_ne hneA, Bool.false_eq_true, ↓reduceIte, pushT]; rw [← (show cp.fvs[(valId x).toNat]![m[i]!.toNat] = k by simpa [hv] using hmv), lookupSlot_get (hwf.sorted _ hx) (by omega) _ hmi, getElem!_pos ts _ (by omega)]
private theorem evalImm_covers {cp t0 R} (hwf : WfProg cp t0) {p : CVal} {ts : Array Term} (hclo : p.isClo = true) (hp : (valId p).toNat < cp.prog.size)
    (hsz : p.slots.size = cp.fvs[(valId p).toNat]!.size) (hts : ts.size = p.slots.size) (hcov : ∀ i (hi : i < p.slots.size), Covers cp R p.slots[i] (ts[i]'(hts ▸ hi)))
    {e : UInt32} {m : Array UInt32} {v : CVal} (he : e.toNat < cp.prog.size) (hmsz : m.size = cp.fvs[e.toNat]!.size)
    (hmap : ∀ i (hi : i < cp.fvs[e.toNat]!.size), ∃ _ : m[i]!.toNat < cp.fvs[(valId p).toNat]!.size, cp.fvs[(valId p).toNat]![m[i]!.toNat] = cp.fvs[e.toNat]![i])
    (hev : evalImm cp.prog e p m = some v) : Covers cp R v (plug (lookupSlot cp.fvs[(valId p).toNat]!.toList ts.toList) cp.asts[e.toNat]!) := by
  unfold evalImm at hev; simp only [he, ↓reduceDIte] at hev; cases hpe : cp.prog[e.toNat] with
  | var slot => rw [hpe] at hev; cases Option.some.inj hev; obtain ⟨_, hast, hsl, hfv⟩ := hwf.varOk e.toNat he slot hpe; obtain ⟨hmi, hmv⟩ := hmap slot.toNat hsl
                rw [hfv] at hmv; rw [hast]; simp only [plug]; rw [← hmv, lookupSlot_get (hwf.sorted _ hp) (by omega) _ hmi, getSlot_eq hclo (by omega)]; exact hcov _ (by omega)
  | lam _ _ => simp only [hpe] at hev; cases Option.some.inj hev; exact mkFromParent_covers hwf hclo hp hsz hts hcov he hmsz hmap
  | app _ _ _ _ => simp only [hpe] at hev; cases hev

def PreState.EqTerm (cp : CompiledProg) (R : Array Term) (target : Term) : PreState → Prop
  | .apply x y stk => ∃ tx ty stkT, target = plugTStk stkT (app tx ty) ∧ Covers cp R x tx ∧ Covers cp R y ty ∧ CoversStk cp R stk stkT
  | .val v => ∃ tv, target = tv ∧ Covers cp R v tv

private theorem unwind_sound {cp t0 R} (hwf : WfProg cp t0) :
    ∀ fuel cur stk res, unwind cp.prog fuel cur stk = some res → ∀ t stkT, Covers cp R cur t → CoversStk cp R stk stkT → res.EqTerm cp R (plugTStk stkT t) := by
  intro fuel; induction fuel with
  | zero => intro _ _ _ h; cases h
  | succ r ih =>
    intro cur stk res h t stkT hcur hstk
    have retCase : ∀ val tv, Covers cp R val tv → t = tv → (if hs : stk.size > 0 then match stk[stk.size - 1] with
        | .appL fn => some (PreState.apply fn val stk.pop) | .arg ac => unwind cp.prog r ac (stk.pop.push (.appL val)) else some (PreState.val val)) = some res → res.EqTerm cp R (plugTStk stkT t) := by
      intro val tv hval ht hret; split at hret
      · rename_i hsz; obtain ⟨frT, restT, rfl, hfr, hrest⟩ := coversStk_pop hsz hstk; generalize htop : stk[stk.size - 1] = fr at hfr hret
        cases hfr with | appL hfn => cases Option.some.inj hret; exact ⟨_, tv, restT, by rw [ht]; rfl, hfn, hval, hrest⟩
                       | arg hac => simpa [ht, plugTStk, plugTFrame] using ih _ _ _ hret _ _ hac (coversStk_push hrest (.appL hval))
      · rename_i hsz; cases Option.some.inj hret; unfold CoversStk at hstk; rw [show stk.toList.reverse = [] by simp [Array.size_eq_zero_iff.mp (show stk.size = 0 by omega)]] at hstk; cases hstk; exact ⟨tv, ht, hval⟩
    cases hcur with
    | hole => unfold unwind at h; simp [valId, hole_not_lt hwf.szLt] at h
    | rigid hr => unfold unwind at h; simp only [valId, rigid_not_lt hwf.szLt, ↓reduceDIte] at h; exact retCase _ _ (.rigid hr) rfl h
    | clo hclo he hsz ts hts hcov =>
      unfold unwind at h; simp only [he, ↓reduceDIte] at h; cases hpe : cp.prog[(valId cur).toNat] with
      | var slot => simp only [hpe] at h; obtain ⟨_, hast, hsl, hfv⟩ := hwf.varOk _ he slot hpe; have hsl' : slot.toNat < cur.slots.size := by omega
                    exact retCase _ (ts[slot.toNat]'(hts ▸ hsl')) (by rw [getSlot_eq hclo hsl']; exact hcov _ hsl') (by rw [hast]; simp only [plug]; rw [← hfv, lookupSlot_get (hwf.sorted _ he) (by omega) slot.toNat hsl]) h
      | lam _ _ => simp only [hpe] at h; exact retCase cur _ (.clo hclo he hsz ts hts hcov) rfl h
      | app f fm a am =>
        simp only [hpe] at h; obtain ⟨hf, ha, hast, hfm, ham, hfmap, hamap⟩ := hwf.appOk _ he f fm a am hpe
        have hpa : plug (lookupSlot cp.fvs[(valId cur).toNat]!.toList ts.toList) cp.asts[(valId cur).toNat]! =
            app (plug (lookupSlot cp.fvs[(valId cur).toNat]!.toList ts.toList) cp.asts[f.toNat]!) (plug (lookupSlot cp.fvs[(valId cur).toNat]!.toList ts.toList) cp.asts[a.toNat]!) := by rw [hast]; rfl
        cases hef : evalImm cp.prog f cur fm with
        | some vf =>
          rw [hef] at h; have hvf := evalImm_covers hwf hclo he hsz hts hcov hf hfm hfmap hef
          cases hea : evalImm cp.prog a cur am with
          | some va => rw [hea] at h; cases Option.some.inj h; exact ⟨_, _, stkT, by rw [hpa], hvf, evalImm_covers hwf hclo he hsz hts hcov ha ham hamap hea, hstk⟩
          | none => rw [hea] at h; rw [hpa]; simpa [plugTStk, plugTFrame] using ih _ _ _ h _ _ (mkFromParent_covers hwf hclo he hsz hts hcov ha ham hamap) (coversStk_push hstk (.appL hvf))
        | none => rw [hef] at h; rw [hpa]; simpa [plugTStk, plugTFrame] using ih _ _ _ h _ _ (mkFromParent_covers hwf hclo he hsz hts hcov hf hfm hfmap) (coversStk_push hstk (.arg (mkFromParent_covers hwf hclo he hsz hts hcov ha ham hamap)))

private theorem returnVal_sound {cp t0 R} (hwf : WfProg cp t0) {ufuel : Nat} {val : CVal} {stk : Array Frame} {res : PreState}
    (h : returnVal cp.prog ufuel val stk = some res) {tv : Term} {stkT : List TFrame} (hv : Covers cp R val tv) (hstk : CoversStk cp R stk stkT) : res.EqTerm cp R (plugTStk stkT tv) := by
  unfold returnVal at h; split at h
  · rename_i hsz; obtain ⟨frT, restT, rfl, hfr, hrest⟩ := coversStk_pop hsz hstk; generalize htop : stk[stk.size - 1] = fr at hfr h
    cases hfr with | appL hfn => cases Option.some.inj h; exact ⟨_, tv, restT, rfl, hfn, hv, hrest⟩ | arg hac => simpa [plugTStk, plugTFrame] using unwind_sound hwf _ _ _ _ h _ _ hac (coversStk_push hrest (.appL hv))
  · rename_i hsz; cases Option.some.inj h; unfold CoversStk at hstk; rw [show stk.toList.reverse = [] by simp [Array.size_eq_zero_iff.mp (show stk.size = 0 by omega)]] at hstk; cases hstk; exact ⟨tv, rfl, hv⟩

private theorem stepBeta1_sound {cp t0 R} (hwf : WfProg cp t0) (ufuel : Nat) {x y : CVal} {stk : Array Frame} {res : PreState}
    (h : stepBeta1 cp.prog ufuel x y stk = some res) {tx ty : Term} {stkT : List TFrame} (hx : Covers cp R x tx) (hy : Covers cp R y ty) (hstk : CoversStk cp R stk stkT) :
    ∃ mid, Beta (plugTStk stkT (app tx ty)) mid ∧ res.EqTerm cp R mid := by
  cases hx with
  | hole => unfold stepBeta1 at h; simp [valId, hole_not_lt hwf.szLt] at h | rigid _ => unfold stepBeta1 at h; simp [valId, rigid_not_lt hwf.szLt] at h
  | @clo x hclo he hsz ts hts hcov =>
    unfold stepBeta1 at h; simp only [he, ↓reduceDIte] at h; cases hpe : cp.prog[(valId x).toNat] with
    | var _ | app _ _ _ _ => simp only [hpe] at h; cases h
    | lam body m =>
      simp only [hpe] at h; obtain ⟨hb, hast, hmsz, hmap⟩ := hwf.lamOk _ he body m hpe; simp only [hb, ↓reduceDIte] at h
      refine ⟨plugTStk stkT (plug (pushT ty (lookupSlot cp.fvs[(valId x).toNat]!.toList ts.toList)) cp.asts[body.toNat]!), by rw [hast]; simp only [plug]; rw [← enter]; exact plugTStk_beta .root, ?_⟩
      cases hpb : cp.prog[body.toNat] with
      | var slot =>
        simp only [hpb] at h; obtain ⟨u, hba, hsl, hbfv⟩ := hwf.varOk _ hb slot hpb; refine returnVal_sound hwf h ?_ hstk
        rw [hba]; rcases hmap slot.toNat hsl with ⟨hv0, hA⟩ | ⟨hvpos, hneA, hmi, hmv⟩
        · rw [hbfv] at hv0; simp [getApplySlot, hA, hv0, plug, pushT, hy]
        · cases hu : u with | zero => rw [hbfv, hu] at hvpos; omega | succ k => simp only [getApplySlot, beq_false_of_ne hneA, Bool.false_eq_true, ↓reduceIte, plug, pushT]; rw [← (show cp.fvs[(valId x).toNat]![m[slot.toNat]!.toNat] = k by simpa [hbfv, hu] using hmv), lookupSlot_get (hwf.sorted _ he) (by omega) _ hmi, getSlot_eq hclo (by omega)]; exact hcov _ (by omega)
      | lam _ _ => simp only [hpb] at h; exact returnVal_sound hwf h (mkApply_covers hwf hclo he hsz hts hcov hy hb hmsz hmap) hstk
      | app _ _ _ _ => simp only [hpb] at h; exact unwind_sound hwf _ _ _ _ h _ _ (mkApply_covers hwf hclo he hsz hts hcov hy hb hmsz hmap) hstk

private theorem runBetas_sound {cp t0 R} (hwf : WfProg cp t0) (ufuel : Nat) :
    ∀ steps x y stk nx ny nstk, runBetas cp.prog ufuel steps x y stk = some (nx, ny, nstk) → ∀ tx ty stkT, Covers cp R x tx → Covers cp R y ty → CoversStk cp R stk stkT →
      ∃ ntx nty nstkT, (if steps = 0 then plugTStk stkT (app tx ty) = plugTStk nstkT (app ntx nty) else Plus (plugTStk stkT (app tx ty)) (plugTStk nstkT (app ntx nty))) ∧
        Covers cp R nx ntx ∧ Covers cp R ny nty ∧ CoversStk cp R nstk nstkT := by
  intro steps; induction steps with
  | zero => intro _ _ _ _ _ _ h tx ty stkT hx hy hs; cases Option.some.inj h; exact ⟨tx, ty, stkT, rfl, hx, hy, hs⟩
  | succ r ih =>
    intro x y stk nx ny nstk h tx ty stkT hx hy hstk; unfold runBetas at h; cases hs1 : stepBeta1 cp.prog ufuel x y stk with
    | none => rw [hs1] at h; cases h
    | some st1 => cases st1 with
      | val _ => rw [hs1] at h; cases h
      | apply x1 y1 stk1 =>
        rw [hs1] at h; obtain ⟨mid, hbeta, tx1, ty1, stkT1, hmid, hx1, hy1, hstk1⟩ := stepBeta1_sound hwf ufuel hs1 hx hy hstk
        obtain ⟨ntx, nty, nstkT, hrest, hnx, hny, hns⟩ := ih x1 y1 stk1 nx ny nstk h tx1 ty1 stkT1 hx1 hy1 hstk1
        rw [hmid] at hbeta; refine ⟨ntx, nty, nstkT, ?_, hnx, hny, hns⟩; simp only [Nat.succ_ne_zero, ↓reduceIte]
        cases r with | zero => simp only [↓reduceIte] at hrest; rw [← hrest]; exact .single hbeta | succ _ => simp only [Nat.succ_ne_zero, ↓reduceIte] at hrest; exact .step hbeta hrest

def PreState.Holds (cp : CompiledProg) (R : Array Term) (t0 : Term) (st : PreState) : Prop := ∃ u target, Steps t0 u ∧ Subterm target u ∧ st.EqTerm cp R target

private theorem runPreStep_sound {cp t0} (hwf : WfProg cp t0) (ufuel : Nat) {rc rc' : Nat} {st st' : PreState} {step : PreStep}
    (hstep : runPreStep cp.prog ufuel rc st step = some (rc', st')) (hhold : ∃ R : Array Term, R.size = rc ∧ st.Holds cp R t0) : ∃ R' : Array Term, R'.size = rc' ∧ st'.Holds cp R' t0 := by
  obtain ⟨R, hRsz, u, target, hst, hsub, heq⟩ := hhold; cases step with
  | beta n => cases n with
    | zero => cases Option.some.inj hstep; exact ⟨R, hRsz, u, target, hst, hsub, heq⟩
    | succ n => cases st with
      | val _ => simp [runPreStep] at hstep
      | apply x y stk =>
        simp only [runPreStep] at hstep; cases hrb : runBetas cp.prog ufuel n x y stk with
        | none => rw [hrb] at hstep; cases hstep
        | some res1 =>
          obtain ⟨x1, y1, stk1⟩ := res1; rw [hrb] at hstep; obtain ⟨st2, hs1, hmk⟩ := Option.map_eq_some_iff.mp hstep; cases hmk
          obtain ⟨tx, ty, stkT, rfl, hx, hy, hstk⟩ := heq; obtain ⟨tx1, ty1, stkT1, hmv, hx1, hy1, hstk1⟩ := runBetas_sound hwf ufuel n _ _ _ _ _ _ hrb _ _ _ hx hy hstk
          have hsteps : Steps (plugTStk stkT (app tx ty)) (plugTStk stkT1 (app tx1 ty1)) := by
            cases n with | zero => simp only [↓reduceIte] at hmv; rw [hmv]; exact .refl | succ _ => simp only [Nat.succ_ne_zero, ↓reduceIte] at hmv; exact hmv.steps
          obtain ⟨u1, hu1, hsub1⟩ := hsub.steps_lift hsteps; obtain ⟨mid, hbeta, hmid⟩ := stepBeta1_sound hwf ufuel hs1 hx1 hy1 hstk1
          obtain ⟨u2, hbu, hsub2⟩ := hsub1.beta_lift hbeta; exact ⟨R, hRsz, u2, mid, (hst.trans hu1).trans (.next hbu .refl), hsub2, hmid⟩
  | wrapRigid => cases st with
    | val _ => simp [runPreStep] at hstep
    | apply x y stk => cases x with
      | rigid _ => simp only [runPreStep] at hstep; split at hstep
                   · rename_i hrc; obtain ⟨st2, hun, hmk⟩ := Option.map_eq_some_iff.mp hstep; cases hmk; obtain ⟨tx, ty, stkT, rfl, _, _, hstk⟩ := heq
                     exact ⟨R.push (app tx ty), by simp [hRsz], u, _, hst, hsub, unwind_sound hwf _ _ _ _ hun _ _ (covers_push_rigid hRsz hrc _) hstk.pushR⟩
                   · cases hstep
      | _ => simp [runPreStep] at hstep
  | pickArg => cases st with
    | val _ => simp [runPreStep] at hstep
    | apply _ y _ => simp only [runPreStep] at hstep; obtain ⟨st2, hun, hmk⟩ := Option.map_eq_some_iff.mp hstep; cases hmk; obtain ⟨_, ty, stkT, rfl, _, hy, _⟩ := heq
                     exact ⟨R, hRsz, u, ty, hst, ((Subterm.right .here).trans (plugTStk_subterm stkT _)).trans hsub, unwind_sound hwf _ _ _ _ hun ty [] hy .nil⟩
  | enterLam => cases st with
    | apply _ _ _ => simp [runPreStep] at hstep
    | val v =>
      obtain ⟨tv, rfl, hv⟩ := heq; cases hv with
      | hole => simp [runPreStep, valId, hole_not_lt hwf.szLt] at hstep | rigid _ => simp [runPreStep, valId, rigid_not_lt hwf.szLt] at hstep
      | @clo v hclo he hsz ts hts hcov =>
        simp only [runPreStep] at hstep; split at hstep
        · rename_i hpair; cases hpe : cp.prog[(valId v).toNat] with
          | var _ | app _ _ _ _ => simp only [hpe] at hstep; cases hstep
          | lam body m =>
            simp only [hpe] at hstep; obtain ⟨hb, hast, hmsz, hmap⟩ := hwf.lamOk _ he body m hpe
            obtain ⟨st2, hun, hmk⟩ := Option.map_eq_some_iff.mp hstep; cases hmk; let R' := (R.map (lift 0)).push (var 0)
            have hmk := mkApply_covers (R := R') hwf hclo he hsz (ts := ts.map (lift 0)) (by simpa using hts) (fun i hi => by simpa [R'] using (hcov i hi).liftR hwf) (covers_push_rigid (by simp [hRsz]) hpair.2 (var 0)) hb hmsz hmap
            have hupEq : plug (pushT (var 0) (lookupSlot cp.fvs[(valId v).toNat]!.toList (ts.map (lift 0)).toList)) cp.asts[body.toNat]! = plug (up (lookupSlot cp.fvs[(valId v).toNat]!.toList ts.toList)) cp.asts[body.toNat]! := by
              apply wfProg_coincide hwf (termSize _) body.toNat hb (Nat.le_refl _); intro i hi; rcases hmap i hi with ⟨hv0, _⟩ | ⟨hvpos, _, hmi, hmv⟩
              · rw [hv0]; rfl
              · cases hv' : cp.fvs[body.toNat]![i] with | zero => omega | succ k => simp only [up, pushT, Function.comp]; rw [← (show cp.fvs[(valId v).toNat]![m[i]!.toNat] = k by simpa [hv'] using hmv), lookupSlot_get (hwf.sorted _ he) (by simp; omega) _ hmi, lookupSlot_get (hwf.sorted _ he) (by omega) _ hmi, Array.getElem_map]
            exact ⟨R', by simp [R', hRsz], u, _, hst, by rw [hupEq]; rw [hast] at hsub; exact (Subterm.body .here).trans hsub, unwind_sound hwf _ _ _ _ hun _ [] hmk .nil⟩
        · cases hstep

private theorem runPre_sound {cp t0} (hwf : WfProg cp t0) (ufuel : Nat) :
    ∀ pre rc st rc' st', runPre cp.prog ufuel pre rc st = some (rc', st') → (∃ R : Array Term, R.size = rc ∧ st.Holds cp R t0) → ∃ R' : Array Term, R'.size = rc' ∧ st'.Holds cp R' t0
  | [], _, _, _, _, h, hh => by cases Option.some.inj h; exact hh
  | s :: ss, rc, st, rc', st', h, hh => by unfold runPre at h; cases hs : runPreStep cp.prog ufuel rc st s with
    | none => rw [hs] at h; cases h | some mid => rw [hs] at h; exact runPre_sound hwf ufuel ss mid.1 mid.2 rc' st' h (runPreStep_sound hwf ufuel hs hh)

-- Pattern Coverage (`coversVal` + pointer-memoized `coversFast`)
def coversVal : CVal → CVal → Bool
  | .hole, _ => true | .rigid a, .rigid b => a == b | .c0 e1, .c0 e2 => e1 == e2
  | .c1 e1 a1, .c1 e2 a2 => e1 == e2 && coversVal a1 a2 | .c2 e1 a1 b1, .c2 e2 a2 b2 => e1 == e2 && coversVal a1 a2 && coversVal b1 b2
  | .c3 e1 a1 b1 c1, .c3 e2 a2 b2 c2 => e1 == e2 && coversVal a1 a2 && coversVal b1 b2 && coversVal c1 c2
  | .cN e1 xs, .cN e2 ys => e1 == e2 && xs.size == ys.size && coversList xs.toList ys.toList | _, _ => false
where coversList : List CVal → List CVal → Bool | [], [] => true | x :: xs, y :: ys => coversVal x y && coversList xs ys | _, _ => false
private theorem coversList_get : ∀ (l1 l2 : List CVal), coversVal.coversList l1 l2 = true → ∀ k (hk1 : k < l1.length) (hk2 : k < l2.length), coversVal l1[k] l2[k] = true
  | [], _, _, _, hk1, _ => by simp at hk1 | _ :: _, [], _, _, _, hk2 => by simp at hk2
  | _ :: r1, _ :: r2, h, k, hk1, hk2 => by simp only [coversVal.coversList, Bool.and_eq_true] at h; cases k with | zero => exact h.1 | succ k => exact coversList_get r1 r2 h.2 k (Nat.lt_of_succ_lt_succ hk1) (Nat.lt_of_succ_lt_succ hk2)

theorem coversVal_sound {cp R} : ∀ p c, coversVal p c = true → ∀ t, Covers cp R c t → Covers cp R p t
  | .hole, _, _, t, _ => .hole t
  | .rigid _, c, h, _, hc => by cases c <;> simp [coversVal] at h; subst h; exact hc
  | .c0 _, c, h, _, hc => by cases c <;> simp [coversVal] at h; subst h; exact hc
  | .c1 e1 a1, c, h, _, hc => by cases c with
    | c1 _ a2 => simp only [coversVal, Bool.and_eq_true, beq_iff_eq] at h; obtain ⟨rfl, ha⟩ := h; cases hc with
      | clo _ he hsz ts hts hcov => exact .clo (c := .c1 e1 a1) rfl he hsz ts hts fun i hi => by match i with | 0 => exact coversVal_sound a1 a2 ha _ (hcov 0 hi) | _ + 1 => simp [CVal.slots] at hi
    | _ => simp [coversVal] at h
  | .c2 e1 a1 b1, c, h, _, hc => by cases c with
    | c2 _ a2 b2 => simp only [coversVal, Bool.and_eq_true, beq_iff_eq] at h; obtain ⟨⟨rfl, ha⟩, hb⟩ := h; cases hc with
      | clo _ he hsz ts hts hcov => exact .clo (c := .c2 e1 a1 b1) rfl he hsz ts hts fun i hi => by match i with | 0 => exact coversVal_sound a1 a2 ha _ (hcov 0 hi) | 1 => exact coversVal_sound b1 b2 hb _ (hcov 1 hi) | _ + 2 => simp [CVal.slots] at hi; omega
    | _ => simp [coversVal] at h
  | .c3 e1 a1 b1 c1, c, h, _, hc => by cases c with
    | c3 _ a2 b2 c2 => simp only [coversVal, Bool.and_eq_true, beq_iff_eq] at h; obtain ⟨⟨⟨rfl, ha⟩, hb⟩, hc2⟩ := h; cases hc with
      | clo _ he hsz ts hts hcov => exact .clo (c := .c3 e1 a1 b1 c1) rfl he hsz ts hts fun i hi => by match i with | 0 => exact coversVal_sound a1 a2 ha _ (hcov 0 hi) | 1 => exact coversVal_sound b1 b2 hb _ (hcov 1 hi) | 2 => exact coversVal_sound c1 c2 hc2 _ (hcov 2 hi) | _ + 3 => simp [CVal.slots] at hi; omega
    | _ => simp [coversVal] at h
  | .cN e1 xs, c, h, _, hc => by cases c with
    | cN _ ys => simp only [coversVal, Bool.and_eq_true, beq_iff_eq] at h; obtain ⟨⟨rfl, hszEq⟩, hl⟩ := h; cases hc with
      | clo _ he hsz ts hts hcov => exact .clo (c := .cN e1 xs) rfl he (by simpa [CVal.slots, valId, hszEq] using hsz) ts (by simpa [CVal.slots, valId, hszEq] using hts) (fun i hi => coversVal_sound xs[i] ys[i] (coversList_get xs.toList ys.toList hl i (by simpa [CVal.slots] using hi) (by simpa [CVal.slots, hszEq] using hi)) _ (hcov i (by simpa [CVal.slots, hszEq] using hi)))
    | _ => simp [coversVal] at h

private def eqCVal : CVal → CVal → Bool
  | .hole, .hole => true | .rigid x, .rigid y => x == y | .c0 x, .c0 y => x == y
  | .c1 x a1, .c1 y a2 => x == y && eqCVal a1 a2 | .c2 x a1 b1, .c2 y a2 b2 => x == y && eqCVal a1 a2 && eqCVal b1 b2
  | .c3 x a1 b1 c1, .c3 y a2 b2 c2 => x == y && eqCVal a1 a2 && eqCVal b1 b2 && eqCVal c1 c2
  | .cN x xs, .cN y ys => x == y && eqList xs.toList ys.toList | _, _ => false
where eqList : List CVal → List CVal → Bool | [], [] => true | x :: xs, y :: ys => eqCVal x y && eqList xs ys | _, _ => false
mutual
private theorem eqCVal_refl : ∀ v, eqCVal v v = true
  | .hole => rfl | .rigid _ | .c0 _ => by simp [eqCVal] | .c1 _ a => by simp [eqCVal, eqCVal_refl a]
  | .c2 _ a b => by simp [eqCVal, eqCVal_refl a, eqCVal_refl b] | .c3 _ a b c => by simp [eqCVal, eqCVal_refl a, eqCVal_refl b, eqCVal_refl c] | .cN _ ⟨xs⟩ => by simp [eqCVal, eqList_refl xs]
private theorem eqList_refl : ∀ l, eqCVal.eqList l l = true | [] => rfl | x :: xs => by simp [eqCVal.eqList, eqCVal_refl x, eqList_refl xs]
end
mutual
private theorem eqCVal_sound : ∀ a b, eqCVal a b = true → a = b
  | .hole, b, h => by cases b <;> simp [eqCVal] at h; rfl | .rigid _, b, h | .c0 _, b, h => by cases b <;> simp [eqCVal] at h; rw [h]
  | .c1 _ a1, b, h => by cases b with | c1 _ a2 => simp [eqCVal] at h; rw [h.1, eqCVal_sound a1 a2 h.2] | _ => simp [eqCVal] at h
  | .c2 _ a1 b1, b, h => by cases b with | c2 _ a2 b2 => simp [eqCVal] at h; rw [h.1.1, eqCVal_sound a1 a2 h.1.2, eqCVal_sound b1 b2 h.2] | _ => simp [eqCVal] at h
  | .c3 _ a1 b1 c1, b, h => by cases b with | c3 _ a2 b2 c2 => simp [eqCVal] at h; rw [h.1.1.1, eqCVal_sound a1 a2 h.1.1.2, eqCVal_sound b1 b2 h.1.2, eqCVal_sound c1 c2 h.2] | _ => simp [eqCVal] at h
  | .cN _ ⟨xs⟩, b, h => by cases b with | cN _ ys => rcases ys with ⟨ys⟩; simp [eqCVal] at h; rw [h.1, eqList_sound xs ys h.2] | _ => simp [eqCVal] at h
private theorem eqList_sound : ∀ l1 l2, eqCVal.eqList l1 l2 = true → l1 = l2
  | [], [], _ => rfl | [], _ :: _, h | _ :: _, [], h => by simp [eqCVal.eqList] at h
  | x1 :: r1, x2 :: r2, h => by simp [eqCVal.eqList] at h; rw [eqCVal_sound x1 x2 h.1, eqList_sound r1 r2 h.2]
end

private def ptrEqCVal (a b : CVal) : Bool := withPtrEq a b (fun _ => eqCVal a b) (fun h => h ▸ eqCVal_refl a)
private structure CovEntry where
  p : CVal
  t : CVal
  res : { b : Bool // b = coversVal p t }
private abbrev CovCache := Std.HashMap (USize × USize) CovEntry
private abbrev CovM (v : Bool) := ∀ (R : Type), [Subsingleton R] → CovCache → ({ b : Bool // b = v } → CovCache → R) → R
private def covPure {v : Bool} (b : Bool) (h : b = v) : CovM v := fun _ _ c k => k ⟨b, h⟩ c
private def covAnd {v1 v2 : Bool} (m1 : CovM v1) (m2 : Unit → CovM v2) : CovM (v1 && v2) := fun R _ c k =>
  m1 R c fun ⟨b1, h1⟩ c1 => if hb : b1 = true then m2 () R c1 fun ⟨b2, h2⟩ c2 => k ⟨b2, by simp [← h1, hb, h2]⟩ c2 else k ⟨false, by simp [← h1, Bool.eq_false_iff.mpr hb]⟩ c1
private def covMemo (p t : CVal) (work : Unit → CovM (coversVal p t)) : CovM (coversVal p t) := fun R _ cache k =>
  let run := fun kp kt => work () R cache fun r c' => k r (c'.insert (kp, kt) ⟨p, t, r⟩)
  withPtrAddr p (fun kp => withPtrAddr t (fun kt => match cache[(kp, kt)]? with
    | some e => if hp : ptrEqCVal e.p p = true then if ht : ptrEqCVal e.t t = true then k (by rw [← eqCVal_sound _ _ hp, ← eqCVal_sound _ _ ht]; exact e.res) cache else run kp kt else run kp kt
    | none => run kp kt) (fun _ _ => Subsingleton.elim _ _)) (fun _ _ => Subsingleton.elim _ _)
private def covCast {v1 v2 : Bool} (h : v1 = v2) (m : CovM v1) : CovM v2 := h ▸ m
private def coversFastM (p t : CVal) : CovM (coversVal p t) := match p, t with
  | .hole, _ => covPure true rfl | .rigid a, .rigid b => covPure (a == b) rfl | .c0 e1, .c0 e2 => covPure (e1 == e2) rfl
  | .c1 e1 a1, .c1 e2 a2 => if h : e1 == e2 then covMemo (.c1 e1 a1) (.c1 e2 a2) fun _ => covCast (by simp [coversVal, h]) (coversFastM a1 a2) else covPure false (by simp [coversVal, show (e1 == e2) = false by simpa using h])
  | .c2 e1 a1 b1, .c2 e2 a2 b2 => if h : e1 == e2 then covMemo (.c2 e1 a1 b1) (.c2 e2 a2 b2) fun _ => covCast (by simp [coversVal, h]) (covAnd (coversFastM a1 a2) fun _ => coversFastM b1 b2) else covPure false (by simp [coversVal, show (e1 == e2) = false by simpa using h])
  | .c3 e1 a1 b1 c1, .c3 e2 a2 b2 c2 => if h : e1 == e2 then covMemo (.c3 e1 a1 b1 c1) (.c3 e2 a2 b2 c2) fun _ => covCast (by simp [coversVal, h]) (covAnd (covAnd (coversFastM a1 a2) fun _ => coversFastM b1 b2) fun _ => coversFastM c1 c2) else covPure false (by simp [coversVal, show (e1 == e2) = false by simpa using h])
  | p, t => covPure (coversVal p t) rfl
def coversFast (p t : CVal) : { b : Bool // b = coversVal p t } :=
  letI : Subsingleton { b : Bool // b = coversVal p t } := ⟨fun x y => Subtype.ext (x.property.trans y.property.symm)⟩
  coversFastM p t _ {} (fun r _ => r)

-- Parsers & Sound Verifiers (`BHR <bits> <pre> <period> <pat>`)
private def countOnes : List Char → Nat → Option (Nat × List Char) | '1' :: cs, acc => countOnes cs (acc + 1) | '0' :: cs, acc => some (acc, cs) | _, _ => none
private def parseBlcAux : Nat → List Char → Nat → Option (Term × List Char)
  | 0, _, _ => none
  | fuel + 1, '0' :: '0' :: cs, d => do let (b, r) ← parseBlcAux fuel cs (d + 1); return (.lam b, r)
  | fuel + 1, '0' :: '1' :: cs, d => do let (f, m) ← parseBlcAux fuel cs d; let (a, r) ← parseBlcAux fuel m d; return (.app f a, r)
  | _ + 1, '1' :: cs, d => do let (idx, r) ← countOnes cs 0; guard (idx < d); return (.var idx, r)
  | _, _, _ => none
def parseBlc (bits : String) : Option Term := do let cs := bits.toList; let (t, rest) ← parseBlcAux (cs.length + 1) cs 0; guard rest.isEmpty; return t
def parsePre (s : String) : Option (List PreStep) :=
  if s == "-" then some [] else (s.splitOn ",").mapM fun tok =>
    if tok == "w" then some .wrapRigid else if tok == "a" then some .pickArg else if tok == "l" then some .enterLam else (tok.toNat?).map .beta
private def mkPatNode (eid : UInt32) (args : Array CVal) : CVal := match args.toList with
  | [] => .c0 eid | [a] => .c1 eid a | [a, b] => .c2 eid a b | [a, b, c] => .c3 eid a b c | _ => .cN eid args
def parsePat (s : String) : Option (CVal × CVal) := do
  let [ixs, iys, nodesStr] := s.splitOn ":" | none
  let ix ← ixs.toNat?
  let iy ← iys.toNat?
  let mut nodes : Array CVal := #[]
  for tok in nodesStr.splitOn "," do
    if tok == "h" then nodes := nodes.push .hole
    else if tok.startsWith "r" then nodes := nodes.push (.rigid (← (tok.drop 1).toString.toNat?).toUInt32)
    else let eStr :: argStrs := tok.splitOn "." | none
         let eid ← eStr.toNat?
         let args ← argStrs.mapM fun aStr => do nodes[← aStr.toNat?]?
         nodes := nodes.push (mkPatNode eid.toUInt32 args.toArray)
  return (← nodes[ix]?, ← nodes[iy]?)

/-- Core verifier: `isLambdaI` is checked on the input term `t` itself. -/
def verifyHoleReturnCore (t : Term) (args : List String) : Option (PLift (¬ HasNormalForm t)) := match args with
  | [preStr, periodStr, patStr] =>
    if hli : isLambdaI t = true then match parsePre preStr, periodStr.toNat?, parsePat patStr with
      | some pre, some period, some (px, py) => if hper : 0 < period then
          let cp := compileTerm t; if hwf : checkWfProg cp t = true then
            let wf := checkWfProg_sound hwf; let ufuel := max 64 (cp.prog.size * 2 + 16)
            match hinit : unwind cp.prog ufuel (.c0 cp.root) #[] with
            | none => none | some st0 => match hpre : runPre cp.prog ufuel pre 0 st0 with
              | some (_, .apply cx cy _) =>
                let c1 := coversFast px cx; let c2 := coversFast py cy
                if hc1 : c1.val = true then if hc2 : c2.val = true then match hloop : runBetas cp.prog ufuel period px py #[] with
                  | some (ax, ay, _) => let c3 := coversFast px ax; let c4 := coversFast py ay
                    if hc3 : c3.val = true then if hc4 : c4.val = true then some ⟨by
                        have hrootCov : Covers cp #[] (.c0 cp.root) t := by
                          have hc0 := Covers.clo (cp := cp) (R := #[]) (c := .c0 cp.root) rfl wf.rootOk.1 (by simp [CVal.slots, valId, wf.rootOk.2.2]) #[] rfl (fun _ hi => by simp [CVal.slots] at hi)
                          simpa [valId, show plug (lookupSlot cp.fvs[cp.root.toNat]!.toList []) cp.asts[cp.root.toNat]! = t by
                            rw [wfProg_coincide wf (termSize _) cp.root.toNat wf.rootOk.1 (Nat.le_refl _) _ var (fun _ hi => by have := wf.rootOk.2.2; omega), identityPlug, wf.rootOk.2.1]] using hc0
                        obtain ⟨R, _, u, target, hsteps, hsub, cxT, cyT, stkT, rfl, hcx, hcy, _⟩ := runPre_sound wf ufuel pre _ _ _ _ hpre ⟨#[], rfl, ⟨t, t, .refl, .here, unwind_sound wf _ _ _ _ hinit t [] hrootCov .nil⟩⟩
                        let α := { p : Term × Term // Covers cp R px p.1 ∧ Covers cp R py p.2 }
                        exact lambdaI_no_chain hli hsteps (fun s : α => app s.val.1 s.val.2) ⟨(cxT, cyT), coversVal_sound px cx (c1.property.symm.trans hc1) cxT hcx, coversVal_sound py cy (c2.property.symm.trans hc2) cyT hcy⟩ ((plugTStk_subterm stkT _).trans hsub) fun s => by
                          obtain ⟨atx, aty, astkT, hmv, hax, hay, _⟩ := runBetas_sound wf ufuel period _ _ _ _ _ _ hloop s.val.1 s.val.2 [] s.property.1 s.property.2 .nil
                          simp only [show period ≠ 0 by omega, ↓reduceIte] at hmv
                          exact ⟨⟨(atx, aty), coversVal_sound px ax (c3.property.symm.trans hc3) atx hax, coversVal_sound py ay (c4.property.symm.trans hc4) aty hay⟩, plugTStk astkT (app atx aty), hmv, plugTStk_subterm astkT (app atx aty)⟩⟩
                    else none else none | none => none else none else none | _ => none else none else none | _, _, _ => none else none | _ => none
/-- Reachable-λI entry point (used by `BlcVerifyExt`): `preStr = "<steps>@<pre>"` walks a witnessed
prefix `t →* u` (`Verify` paths, `-` = none), checks `isLambdaI u` and pulls back via `backwards`. -/
def verifyHoleReturnTerm (t : Term) (args : List String) : Option (PLift (¬ HasNormalForm t)) := match args with
  | [preStr, periodStr, patStr] => match preStr.splitOn "@" with
    | [reach, pre] => do
      let ps ← if reach == "-" then some [] else (reach.splitOn ",").mapM Limb.Verify.parsePath
      let ⟨u, hp⟩ ← Limb.Verify.walk t ps
      let ⟨h⟩ ← verifyHoleReturnCore u [pre, periodStr, patStr]
      return ⟨backwards hp h⟩
    | _ => verifyHoleReturnCore t args
  | _ => none

def verifyBlcHoleReturn (bits preStr periodStr patStr : String) : Bool :=
  match parseBlc bits with | none => false | some t => (verifyHoleReturnTerm t [preStr, periodStr, patStr]).isSome
theorem verifyBlcHoleReturn_sound {bits preStr periodStr patStr : String} (h : verifyBlcHoleReturn bits preStr periodStr patStr = true) :
    ∃ t, parseBlc bits = some t ∧ ¬ HasNormalForm t := by
  unfold verifyBlcHoleReturn at h; cases hp : parseBlc bits with | none => simp [hp] at h | some t => simp only [hp] at h; cases hv : verifyHoleReturnTerm t [preStr, periodStr, patStr] with | none => simp [hv] at h | some pf => exact ⟨t, rfl, pf.down⟩
def verifyBlcHoleReturnLine (args : List String) : Bool := match args with | ["BHR", bits, preStr, periodStr, patStr] => verifyBlcHoleReturn bits preStr periodStr patStr | _ => false
theorem verifyBlcHoleReturnLine_sound {args : List String} (h : verifyBlcHoleReturnLine args = true) : ∃ bits t, args[1]? = some bits ∧ parseBlc bits = some t ∧ ¬ HasNormalForm t := by
  unfold verifyBlcHoleReturnLine at h; split at h <;> first | (rename_i bits _ _ _; obtain ⟨t, hp, hd⟩ := verifyBlcHoleReturn_sound h; exact ⟨bits, t, rfl, hp, hd⟩) | cases h

-- Positive `#guard`s (BLC45 Row50 + BLC45 Row34 / LID 400090833) & negative controls (`I`, `c2 c2`)
#guard verifyBlcHoleReturnLine ("BHR 010001101000011000010111000000111001111010110 2 18 0:1:18,16.0".splitOn " ") == true
#guard verifyBlcHoleReturnLine ("BHR 010001100110100001100000011110000111100110110 10,l,1,l,7,w,w,1,w,12,l,1,l,7,w,w,1,w,12,l,1,l,7,w,w,1,w,4,w,38,l,1,l,7,w,w,1,w,4,l,7,w,w,1,w,4,w,19,w,w,1,w,4,w,19,w,w,1,w,49,w,w,1,w,4,w,75,w,w,1,w,36,w,w,1,w,4,w,19,w,w,1,w,4,w,19,w,w,1,w,20,w,w,1,w,4,w,19,w,w,1,w,4,w,11,w,w,1,w,32,w,w,1,w,36,w,w,1,w,8,w,w,1,w,24 29 17:36:r64,r4,18,16.2,16.3,15.4.2,15.1.5,13.0.6,13.7.4,15.7.8,15.9.3,13.10.6,13.11.4,15.11.12,15.13.3,h,15.15.15,13.14.16,r70,13.18.6,13.19.4,15.19.20,15.21.3,13.22.6,13.23.4,15.23.24,13.14.25,15.26.2,13.15.6,13.28.4,15.28.29,15.30.3,13.31.6,13.32.4,15.32.33,13.27.34,15.35.2".splitOn " ") == true
-- Reachable-λI: erasing `(λa. Row50) I` reaches λI `Row50` after one root beta (`r@` prefix)
#guard verifyBlcHoleReturnLine ("BHR 01000100011010000110000101110000001110011110101100010 r@2 18 0:1:18,16.0".splitOn " ") == true
#guard verifyBlcHoleReturnLine ("BHR 01000100011010000110000101110000001110011110101100010 2 18 0:1:18,16.0".splitOn " ") == false
#guard verifyBlcHoleReturnLine ["BHR", "0010", "-", "1", "0:0:h"] == false
#guard verifyBlcHoleReturnLine ["BHR", "0100000111001110100000011100111010", "-", "1", "0:0:h"] == false
end Limb.Theory.HoleReturn
