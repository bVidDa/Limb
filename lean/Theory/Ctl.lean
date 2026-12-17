import Std.Data.HashSet
import Std.Data.HashMap
import Height
import Recurrence
import Routes
import Verify
import Theory.Schemes

/-!
Compute-then-check CPS Krivine-Full CTL divergence verifier (`Tag K` / `BCTL`).
1. Big-step completeness: `HasNormalForm t → EvalSpec true t none ∧ ∃ r, EvalSpec false t r`.
2. Concrete closures (`Clos`), parallel substitution (`psub`), and `Clos.liftC` commuting with `lift 0`.
3. `CtlTable` witness + verified `checkCtlTable_sound` (5 closure invariants + non-empty return stack);
   zero algebraic proofs about `project`/`depth` or worklist termination.
4. Untrusted deterministic fuel-bounded `buildCtlTable` (no `partial`) feeding `checkCtlTable`.
5. Wire formats `BCTL <bits> <pre|-> <req|-> <0|1> <stack> <depth> <0|1> <limit>` and
   `K <lid> ...`, strict `audit`, and compile-time `#guard` tests.
Zero `sorry`, zero `axiom`, zero `partial`, zero warnings, standard Lean axioms only.
-/
namespace Limb.Theory.Ctl
open Limb.Trap Limb.Trap.Term Limb.Verify Limb.Recurrence Limb.Theory.Schemes

-- ============================================================================
-- Part 1: Big-Step Normalization Completeness (`FullNorm` & `EvalSpec`)
-- ============================================================================

theorem neutral_h2r {t : Term} (h : Limb.Height.Neutral t) : Limb.Recurrence.Neutral t := by
  induction h with | ref => exact .var | ap _ ih => exact .ap ih

theorem neutral_r2h {t : Term} (h : Limb.Recurrence.Neutral t) : Limb.Height.Neutral t := by
  induction h with | var => exact .ref | ap _ ih => exact .ap ih

inductive FullNorm : Term → Prop where
  | var : FullNorm (.var i)
  | lam : FullNorm b → FullNorm (.lam b)
  | app : Limb.Recurrence.Neutral f → FullNorm f → FullNorm a → FullNorm (.app f a)
  | head : Limb.Height.Head t u → FullNorm u → FullNorm t

theorem hasNormalForm_fullNorm {t : Term} (h : HasNormalForm t) : FullNorm t := by
  obtain ⟨nf, hst, hnf⟩ := h
  suffices ∀ m t nf, Limb.Recurrence.size nf ≤ m → Steps t nf → Normal nf → FullNorm t from
    this _ t nf (Nat.le_refl _) hst hnf
  intro m; induction m using Nat.strongRecOn with | ind m ih =>
  intro t nf hsz hst hnf
  obtain ⟨_, hstop⟩ := Limb.Height.standard ⟨nf, hst, hnf⟩
  induction hstop generalizing nf with
  | lam =>
    obtain ⟨b', rfl, hb⟩ := Limb.Recurrence.splitLam hst rfl
    exact .lam (ih (Limb.Recurrence.size b') (by simp [Limb.Recurrence.size] at hsz; omega)
      _ b' (Nat.le_refl _) hb fun ⟨u, p⟩ => hnf ⟨.lam u, .body p⟩)
  | neu hn =>
    have hnr := neutral_h2r hn; clear hn
    induction hnr generalizing nf with
    | var => exact .var
    | @ap f a hrf ihf =>
      obtain ⟨g, b, rfl, hfg, hab⟩ := Limb.Recurrence.splitApp hst rfl hrf
      have hsf : Limb.Recurrence.size g < m := by simp [Limb.Recurrence.size] at hsz; omega
      have hsa : Limb.Recurrence.size b < m := by simp [Limb.Recurrence.size] at hsz; omega
      exact .app hrf (ihf g (by omega) hfg fun ⟨u, p⟩ => hnf ⟨.app u b, .left p⟩)
        (ih _ hsa a b (Nat.le_refl _) hab fun ⟨u, p⟩ => hnf ⟨.app g u, .right p⟩)
  | step hhead _ ihs =>
    obtain ⟨w, h1, h2⟩ := confluence (.next hhead.beta .refl) hst
    obtain rfl := Limb.Recurrence.same h2 hnf
    exact .head hhead (ihs nf hsz h1 hnf)

inductive EvalSpec : Bool → Term → Option Term → Prop where
  | var (q : Bool) (i : Nat) : EvalSpec q (.var i) none
  | lam_whnf (b : Term) : EvalSpec false (.lam b) (some b)
  | lam_full {b : Term} : EvalSpec true b none → EvalSpec true (.lam b) none
  | app_beta {q f a b res} :
      EvalSpec false f (some b) → EvalSpec q (subst 0 a b) res → EvalSpec q (.app f a) res
  | app_neu {q f a} :
      EvalSpec false f none → EvalSpec true a none → EvalSpec q (.app f a) none

theorem EvalSpec.head {q t u res} (h : Limb.Height.Head t u) (e : EvalSpec q u res) :
    EvalSpec q t res := by
  induction h generalizing q res with
  | root => exact .app_beta (.lam_whnf _) e
  | left _ ih => cases e with
    | app_beta ef eb => exact .app_beta (ih ef) eb
    | app_neu ef ea => exact .app_neu (ih ef) ea

theorem fullNorm_evalSpec {t : Term} (h : FullNorm t) :
    EvalSpec true t none ∧ (∃ r, EvalSpec false t r) ∧
      (Limb.Recurrence.Neutral t → EvalSpec false t none) := by
  induction h with
  | var => exact ⟨.var true _, ⟨none, .var false _⟩, fun _ => .var false _⟩
  | lam _ ih => exact ⟨.lam_full ih.1, ⟨some _, .lam_whnf _⟩, fun hn => by cases hn⟩
  | app hnf _ _ ihf iha =>
    have hf0 := ihf.2.2 hnf
    exact ⟨.app_neu hf0 iha.1, ⟨none, .app_neu hf0 iha.1⟩, fun _ => .app_neu hf0 iha.1⟩
  | head hh _ ih =>
    obtain ⟨r, hr⟩ := ih.2.1
    exact ⟨ih.1.head hh, ⟨r, hr.head hh⟩, fun hn => False.elim ((neutral_r2h hn).noHead hh)⟩

theorem hasNormalForm_wrap {d : Nat} {t : Term} (h : HasNormalForm t) : HasNormalForm (wrap d t) := by
  induction d with
  | zero => exact h
  | succ _ ih =>
    obtain ⟨nf, hst, hnf⟩ := ih
    exact ⟨.lam nf, hst.context lam Beta.body, fun ⟨_, p⟩ => by cases p with | body q => exact hnf ⟨_, q⟩⟩

-- ============================================================================
-- Part 2: Parallel Substitution, Concrete Closures, and Code Matching
-- ============================================================================

def liftN : Nat → Term → Term | 0, t => t | k + 1, t => lift 0 (liftN k t)

theorem liftN_lift (k c : Nat) (t : Term) : lift (k + c) (liftN k t) = liftN k (lift c t) := by
  induction k with
  | zero => simp [liftN]
  | succ k ih => simp only [liftN, Nat.succ_add]; rw [← lift_lift _ (Nat.zero_le (k + c)), ih]

theorem liftN_lift0 (k : Nat) (t : Term) : lift k (liftN k t) = liftN (k + 1) t := by
  have h := liftN_lift k 0 t; rw [Nat.add_zero] at h; rw [h]; clear h
  induction k with | zero => rfl | succ _ ih => simp only [liftN, ih]

theorem subst_liftN_succ (k : Nat) (a t : Term) : subst k a (liftN (k + 1) t) = liftN k t := by
  rw [← liftN_lift0 k t, sub_lift]

theorem liftN_var0 (k : Nat) : liftN k (.var 0) = .var k := by
  induction k with | zero => rfl | succ _ ih => simp [liftN, ih, lift]

def psub (k : Nat) (env : List Term) : Term → Term
  | .var i => if i < k then .var i else match env[i - k]? with
      | some u => liftN k u | none => .var (i - env.length)
  | .lam b => .lam (psub (k + 1) env b)
  | .app f a => .app (psub k env f) (psub k env a)

theorem psub_nil (k : Nat) (t : Term) (hc : Batch.closedAt k t = true) : psub k [] t = t := by
  induction t generalizing k with
  | var i => simp only [Batch.closedAt, decide_eq_true_eq] at hc; simp [psub, hc]
  | lam _ ih => exact congrArg lam (ih (k + 1) hc)
  | app _ _ il ir => simp only [Batch.closedAt, Bool.and_eq_true] at hc; exact app_eq (il k hc.1) (ir k hc.2)

theorem lift_psub (k : Nat) (env : List Term) (t : Term) (hc : Batch.closedAt (k + env.length) t = true) :
    lift k (psub k env t) = psub k (env.map (lift 0)) t := by
  induction t generalizing k with
  | var i =>
    simp only [Batch.closedAt, decide_eq_true_eq] at hc; simp only [psub]
    by_cases hi : i < k
    · simp [hi, lift]
    · simp only [hi, ↓reduceIte, List.getElem?_map]
      cases hget : env[i - k]? with
      | none => have := List.getElem?_eq_none_iff.mp hget; omega
      | some u => simp only [Option.map_some]; rw [← liftN_lift k 0 u, Nat.add_zero]
  | lam b ih =>
    simp only [psub, lift]; simp only [Batch.closedAt] at hc
    exact congrArg lam (ih (k + 1) (by rwa [show k + 1 + env.length = k + env.length + 1 by omega]))
  | app _ _ il ir => simp only [Batch.closedAt, Bool.and_eq_true] at hc; exact app_eq (il k hc.1) (ir k hc.2)

theorem psub_succ_eq_cons (k : Nat) (env : List Term) (t : Term)
    (hc : Batch.closedAt (k + 1 + env.length) t = true) :
    psub (k + 1) env t = psub k (.var 0 :: env.map (lift 0)) t := by
  induction t generalizing k with
  | var i =>
    simp only [Batch.closedAt, decide_eq_true_eq] at hc; simp only [psub]
    by_cases hi : i < k
    · simp [hi, show i < k + 1 by omega]
    · by_cases heq : i = k
      · subst heq; simp [liftN_var0]
      · have hne : ¬ i < k + 1 := by omega
        have hsub : i - k = (i - (k + 1)) + 1 := by omega
        simp only [hi, hne, ↓reduceIte, hsub, List.getElem?_cons_succ, List.getElem?_map]
        cases hget : env[i - (k + 1)]? with
        | none => have := List.getElem?_eq_none_iff.mp hget; omega
        | some u => simp only [Option.map_some]; rw [← liftN_lift0 k u, ← liftN_lift k 0 u, Nat.add_zero]
  | lam b ih =>
    simp only [psub]; simp only [Batch.closedAt] at hc
    exact congrArg lam (ih (k + 1) (by rwa [show k + 1 + 1 + env.length = k + 1 + env.length + 1 by omega]))
  | app _ _ il ir => simp only [Batch.closedAt, Bool.and_eq_true] at hc; exact app_eq (il k hc.1) (ir k hc.2)

theorem subst_psub (k : Nat) (a : Term) (env : List Term) (t : Term)
    (hc : Batch.closedAt (k + 1 + env.length) t = true) :
    subst k (liftN k a) (psub (k + 1) env t) = psub k (a :: env) t := by
  induction t generalizing k with
  | var i =>
    simp only [Batch.closedAt, decide_eq_true_eq] at hc; simp only [psub]
    by_cases hi : i < k
    · simp [hi, show i < k + 1 by omega, subst]
    · by_cases heq : i = k
      · subst heq; simp [subst]
      · have hne : ¬ i < k + 1 := by omega
        have hsub : i - k = (i - (k + 1)) + 1 := by omega
        simp only [hi, hne, ↓reduceIte, hsub, List.getElem?_cons_succ]
        cases hget : env[i - (k + 1)]? with
        | none => have := List.getElem?_eq_none_iff.mp hget; omega
        | some u => exact subst_liftN_succ k (liftN k a) u
  | lam b ih =>
    simp only [psub, subst]; simp only [Batch.closedAt] at hc
    exact congrArg lam (ih (k + 1) (by rwa [show k + 1 + 1 + env.length = k + 1 + env.length + 1 by omega]))
  | app _ _ il ir => simp only [Batch.closedAt, Bool.and_eq_true] at hc; exact app_eq (il k hc.1) (ir k hc.2)

inductive Instr where | var (i : Nat) | lam (body : Nat) | app (f a : Nat) deriving DecidableEq, Repr

def checkCode (code : Array Instr) : Nat → Term → Bool
  | x, .var i => code[x]? == some (.var i)
  | x, .lam b => match code[x]? with | some (.lam bi) => checkCode code bi b | _ => false
  | x, .app f a => match code[x]? with | some (.app fi ai) => checkCode code fi f && checkCode code ai a | _ => false

inductive Clos where | rigid (idx : Nat) | thunk (x : Nat) (u : Term) (env : List Clos)

def Clos.denot : Clos → Term
  | .rigid idx => .var idx
  | .thunk _ u env => psub 0 (env.attach.map fun ⟨c, _⟩ => c.denot) u

def Clos.liftC : Clos → Clos
  | .rigid idx => .rigid (idx + 1)
  | .thunk x u env => .thunk x u (env.attach.map fun ⟨c, _⟩ => c.liftC)

def Clos.depth : Clos → Nat
  | .rigid _ => 0
  | .thunk _ _ env => (env.attach.map fun ⟨c, _⟩ => c.depth).foldl max 0 + 1

theorem map_attach_eq {α β : Type} (f : α → β) (l : List α) :
    l.attach.map (fun ⟨x, _⟩ => f x) = l.map f := by
  induction l with | nil => rfl | cons x _ ih => simp only [List.attach_cons, List.map_cons, List.map_map]; exact congrArg (f x :: ·) ih

theorem Clos.denot_thunk (x : Nat) (u : Term) (env : List Clos) :
    (Clos.thunk x u env).denot = psub 0 (env.map Clos.denot) u := by rw [Clos.denot, map_attach_eq]

theorem Clos.liftC_thunk (x : Nat) (u : Term) (env : List Clos) :
    (Clos.thunk x u env).liftC = .thunk x u (env.map Clos.liftC) := by rw [Clos.liftC, map_attach_eq]

theorem Clos.depth_thunk (x : Nat) (u : Term) (env : List Clos) :
    (Clos.thunk x u env).depth = (env.map Clos.depth).foldl max 0 + 1 := by rw [Clos.depth, map_attach_eq]

inductive ClosWf (code : Array Instr) : Clos → Prop where
  | rigid (idx : Nat) : ClosWf code (.rigid idx)
  | thunk {x u env} : checkCode code x u = true → Batch.closedAt env.length u = true →
      (∀ c ∈ env, ClosWf code c) → ClosWf code (.thunk x u env)

theorem ClosWf.liftC {code : Array Instr} {c : Clos} (hw : ClosWf code c) : ClosWf code c.liftC := by
  induction hw with
  | rigid idx => rw [Clos.liftC]; exact .rigid (idx + 1)
  | thunk hcc hc _ ih =>
    rw [Clos.liftC_thunk]
    exact .thunk hcc (by simpa using hc) fun c' hm => by obtain ⟨c0, h0, rfl⟩ := List.mem_map.mp hm; exact ih c0 h0

theorem ClosWf.denot_liftC {code : Array Instr} {c : Clos} (hw : ClosWf code c) :
    c.liftC.denot = lift 0 c.denot := by
  induction hw with
  | rigid idx => simp [Clos.liftC, Clos.denot, lift]
  | @thunk x u env _ hc _ ih =>
    rw [Clos.liftC_thunk, Clos.denot_thunk, Clos.denot_thunk]
    have hmap : ∀ l : List Clos, (∀ c' ∈ l, c'.liftC.denot = lift 0 c'.denot) →
        (l.map Clos.liftC).map Clos.denot = (l.map Clos.denot).map (lift 0) := fun l hl => by
      induction l with | nil => rfl | cons y _ ihl =>
        simp only [List.map_cons, hl y (List.mem_cons_self ..), ihl (fun z hz => hl z (List.mem_cons_of_mem _ hz))]
    rw [hmap env ih, ← lift_psub 0 (env.map Clos.denot) u (by simpa using hc)]

-- ============================================================================
-- Part 3: Abstract `CtlTable`, Verified Checker `checkCtlTable`, and Soundness
-- ============================================================================

abbrev Bind := Option (Nat × Option Nat)
abbrev Frame := Nat × Nat × Bool
abbrev Stack := List Frame
abbrev StateKey := Nat × Nat × Bool × Stack
abbrev RetVal := Option (Nat × Nat)

structure CtlTable where
  code : Array Instr
  envs : Array (List Bind)
  envMap : Std.HashMap (List Bind) Nat
  projHint : Array (Option Nat)
  states : Std.HashSet StateKey
  lifts : Std.HashSet (Bind × Nat)
  reads : Std.HashSet (Bind × Bool × Stack)
  pops : Std.HashSet (Stack × Stack)
  returns : Std.HashSet (Stack × RetVal)
  liftsByBind : Std.HashMap Bind (List Nat)
  popsByStack : Std.HashMap Stack (List Stack)

def lookupEnvId (tbl : CtlTable) (row : List Bind) : Option Nat :=
  match tbl.envMap[row]? with
  | some idx => if tbl.envs[idx]? == some row then some idx else none
  | none => none

theorem lookupEnvId_sound {tbl : CtlTable} {row : List Bind} {idx : Nat}
    (h : lookupEnvId tbl row = some idx) : tbl.envs[idx]? = some row := by
  unfold lookupEnvId at h
  cases hm : tbl.envMap[row]? with | none => simp [hm] at h | some _ =>
    simp only [hm] at h; split at h
    · rename_i heq; cases Option.some.inj h; exact (beq_iff_eq ..).mp heq
    · cases h

def checkResume (tbl : CtlTable) (forward : Bool) (ax a : Nat) (aq : Bool)
    (val : RetVal) (sParent : Stack) : Bool :=
  match val with
  | none => tbl.states.contains (ax, a, true, sParent)
  | some (bx, e) =>
    match tbl.envs[e]? with
    | none => false
    | some rowE =>
      match forward, tbl.code[ax]? with
      | true, some (.var i) =>
        match tbl.envs[a]? with
        | some rowA => match rowA[i]? with
          | some b => match lookupEnvId tbl (b :: rowE) with
            | some e' => tbl.states.contains (bx, e', aq, sParent) | none => false
          | none => false
        | none => false
      | _, _ =>
        let b : Bind := some (ax, tbl.projHint[a]?.join)
        tbl.lifts.contains (b, a) && match lookupEnvId tbl (b :: rowE) with
          | some e' => tbl.states.contains (bx, e', aq, sParent) | none => false

def checkState (tbl : CtlTable) (stack : Nat) (st : StateKey) : Bool :=
  let (x, e, q, s) := st
  match tbl.envs[e]?, tbl.code[x]? with
  | some row, some (.var i) => match row[i]? with
    | some none => tbl.returns.contains (s, none)
    | some (some p) => tbl.reads.contains (some p, q, s) | none => false
  | some row, some (.lam bx) =>
    if q then match lookupEnvId tbl (none :: row) with
      | some e' => tbl.states.contains (bx, e', true, s) | none => false
    else tbl.returns.contains (s, some (bx, e))
  | some _, some (.app fx ax) =>
    let sNew : Stack := (ax, e, q) :: s.take (stack - 1)
    tbl.pops.contains (sNew, s) && tbl.states.contains (fx, e, false, sNew)
  | _, _ => false

def checkCtlTable (tbl : CtlTable) (root : Nat) (t : Term) (full forward : Bool) (stack : Nat) : Bool :=
  checkCode tbl.code root t && Batch.closedAt 0 t && (tbl.envs[0]? == some []) &&
  tbl.states.contains (root, 0, full, []) &&
  tbl.states.toList.all (checkState tbl stack) &&
  tbl.lifts.toList.all (fun (b, a) => (tbl.liftsByBind.getD b []).contains a) &&
  tbl.reads.toList.all (fun (b, q, s) => match b with
    | none => false
    | some (x, _) => (tbl.liftsByBind.getD b []).all fun a => tbl.states.contains (x, a, q, s)) &&
  tbl.pops.toList.all (fun (sNew, sPar) => (tbl.popsByStack.getD sNew []).contains sPar) &&
  tbl.returns.toList.all (fun (sNew, val) => match sNew with
    | [] => false
    | (ax, a, aq) :: _ => (tbl.popsByStack.getD sNew []).all fun sPar => checkResume tbl forward ax a aq val sPar)

inductive ClosRel (tbl : CtlTable) : Clos → Bind → Prop where
  | rigid (idx : Nat) : ClosRel tbl (.rigid idx) none
  | thunk {x u env a p row} : (some (x, p), a) ∈ tbl.lifts → tbl.envs[a]? = some row →
      env.length = row.length →
      (∀ i (h1 : i < env.length) (h2 : i < row.length), ClosRel tbl env[i] row[i]) →
      ClosRel tbl (.thunk x u env) (some (x, p))

def EnvRel (tbl : CtlTable) (env : List Clos) (e : Nat) : Prop :=
  ∃ row, tbl.envs[e]? = some row ∧ env.length = row.length ∧
    ∀ i (h1 : i < env.length) (h2 : i < row.length), ClosRel tbl env[i] row[i]

theorem ClosRel.liftC {tbl : CtlTable} {c : Clos} {b : Bind} (h : ClosRel tbl c b) :
    ClosRel tbl c.liftC b := by
  induction h with
  | rigid idx => rw [Clos.liftC]; exact .rigid (idx + 1)
  | thunk hlift hrow hlen _ ih =>
    rw [Clos.liftC_thunk]
    exact .thunk hlift hrow (by simpa using hlen) fun i h1 h2 => by
      simp only [List.getElem_map]; exact ih i (by simpa using h1) h2

theorem EnvRel.liftCons {tbl : CtlTable} {env : List Clos} {e e' : Nat} {row : List Bind}
    (he : EnvRel tbl env e) (hrow : tbl.envs[e]? = some row) (he' : tbl.envs[e']? = some (none :: row)) :
    EnvRel tbl (.rigid 0 :: env.map Clos.liftC) e' := by
  obtain ⟨row', hrow', hlen, hall⟩ := he; rw [hrow] at hrow'; cases Option.some.inj hrow'
  refine ⟨none :: row, he', by simpa using hlen, fun i h1 h2 => ?_⟩
  cases i with
  | zero => exact .rigid 0
  | succ i => simp only [List.getElem_cons_succ, List.getElem_map]; exact (hall i (by simpa using Nat.lt_of_succ_lt_succ h1) (Nat.lt_of_succ_lt_succ h2)).liftC

theorem hashSet_all {α : Type} [BEq α] [Hashable α] [LawfulBEq α]
    {s : Std.HashSet α} {P : α → Bool} (hall : s.toList.all P = true) {x : α} (hx : x ∈ s) : P x = true :=
  List.all_eq_true.mp hall x (Std.HashSet.mem_toList.mpr hx)

theorem foldl_max_ge (l : List Nat) (acc : Nat) : acc ≤ l.foldl max acc ∧ ∀ v ∈ l, v ≤ l.foldl max acc := by
  induction l generalizing acc with
  | nil => exact ⟨Nat.le_refl _, fun _ h => by cases h⟩
  | cons y _ ih =>
    have ⟨h1, h2⟩ := ih (max acc y)
    refine ⟨Nat.le_trans (Nat.le_max_left _ _) h1, fun v hv => ?_⟩
    rcases List.mem_cons.mp hv with rfl | htl; exact Nat.le_trans (Nat.le_max_right _ _) h1; exact h2 v htl

theorem checkCtlTable_sound {tbl root t full forward stack}
    (hchk : checkCtlTable tbl root t full forward stack = true) : ¬ HasNormalForm t := by
  unfold checkCtlTable at hchk
  simp only [Bool.and_eq_true, beq_iff_eq, Std.HashSet.contains_iff_mem] at hchk
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hCode, hClosed⟩, hEnv0⟩, hInit⟩, hStates⟩, hLiftsIdx⟩, hReads⟩, hPopsIdx⟩, hRets⟩ := hchk
  have hJoinRead : ∀ {x p a q s}, (some (x, p), a) ∈ tbl.lifts → (some (x, p), q, s) ∈ tbl.reads →
      (x, a, q, s) ∈ tbl.states := by
    intro x p a q s hla hrb
    have hmemA : a ∈ tbl.liftsByBind.getD (some (x, p)) [] := by simpa [List.contains_eq_mem] using hashSet_all hLiftsIdx hla
    exact Std.HashSet.contains_iff_mem.mp (List.all_eq_true.mp (hashSet_all hReads hrb) a hmemA)
  have hJoinRet : ∀ {sNew sPar val}, (sNew, val) ∈ tbl.returns → (sNew, sPar) ∈ tbl.pops →
      ∃ ax a aq rest, sNew = (ax, a, aq) :: rest ∧ checkResume tbl forward ax a aq val sPar = true := by
    intro sNew sPar val hret hpop
    have hmemP : sPar ∈ tbl.popsByStack.getD sNew [] := by simpa [List.contains_eq_mem] using hashSet_all hPopsIdx hpop
    have hr := hashSet_all hRets hret
    cases sNew with | nil => cases hr | cons hd tl => rcases hd with ⟨ax, a, aq⟩; exact ⟨ax, a, aq, tl, rfl, List.all_eq_true.mp hr sPar hmemP⟩
  have hNoEmptyRet : ∀ {val}, ([], val) ∉ tbl.returns := fun hmem => by have hr := hashSet_all hRets hmem; cases hr
  have hStepVar : ∀ {q u x j env e s d}, (env.map Clos.depth).foldl max 0 ≤ d →
      checkCode tbl.code x (.var j) = true → Batch.closedAt env.length (.var j) = true →
      (∀ c ∈ env, ClosWf tbl.code c) → psub 0 (env.map Clos.denot) (.var j) = u →
      EnvRel tbl env e → (x, e, q, s) ∈ tbl.states →
      (∃ idx, u = .var idx ∧ (s, none) ∈ tbl.returns) ∨
       ∃ x' u' env' a, (env'.map Clos.depth).foldl max 0 < d ∧ checkCode tbl.code x' u' = true ∧
        Batch.closedAt env'.length u' = true ∧ (∀ c ∈ env', ClosWf tbl.code c) ∧
        psub 0 (env'.map Clos.denot) u' = u ∧ EnvRel tbl env' a ∧ (x', a, q, s) ∈ tbl.states := by
    intro q u x j env e s d hd hcu hcl hwf hden henv hst
    have hcs := hashSet_all hStates hst; unfold checkState at hcs
    obtain ⟨row, hrow, hlen, hall⟩ := henv
    have hcx : tbl.code[x]? = some (.var j) := (beq_iff_eq ..).mp hcu
    simp only [Batch.closedAt, decide_eq_true_eq] at hcl
    have hjr : j < row.length := by omega
    simp only [hrow, hcx, List.getElem?_eq_getElem hjr] at hcs
    have hrel := hall j hcl hjr
    simp only [psub, Nat.not_lt_zero, ↓reduceIte, Nat.sub_zero, List.getElem?_map,
      List.getElem?_eq_getElem hcl, Option.map_some, liftN] at hden
    have hwfj := hwf env[j] (List.getElem_mem hcl)
    have hle := (foldl_max_ge (env.map Clos.depth) 0).2 _ (List.mem_map.mpr ⟨env[j], List.getElem_mem hcl, rfl⟩)
    generalize hce : env[j] = cj at hrel hden hwfj hle
    generalize hre : row[j] = rj at hrel hcs
    cases hrel with
    | rigid idx =>
      rw [Clos.denot] at hden
      exact Or.inl ⟨idx, hden.symm, Std.HashSet.contains_iff_mem.mp hcs⟩
    | @thunk x' u' env' a p row' hlift hrow' hlen' hall' =>
      have hst' := hJoinRead hlift (Std.HashSet.contains_iff_mem.mp hcs)
      cases hwfj with | thunk hcu' hcl' hwf' =>
        rw [Clos.denot_thunk] at hden; rw [Clos.depth_thunk] at hle
        exact Or.inr ⟨x', u', env', a, by omega, hcu', hcl', hwf', hden, ⟨row', hrow', hlen', hall'⟩, hst'⟩
  have hEval : ∀ {q u res}, EvalSpec q u res →
      ∀ (d x : Nat) (u0 : Term) (env : List Clos) (e : Nat) (s : Stack),
        (env.map Clos.depth).foldl max 0 ≤ d → checkCode tbl.code x u0 = true →
        Batch.closedAt env.length u0 = true → (∀ c ∈ env, ClosWf tbl.code c) →
        psub 0 (env.map Clos.denot) u0 = u → EnvRel tbl env e → (x, e, q, s) ∈ tbl.states →
        match res with
        | none => (s, none) ∈ tbl.returns
        | some b => ∃ bx be b0 envB, (s, some (bx, be)) ∈ tbl.returns ∧ checkCode tbl.code bx b0 = true ∧
            Batch.closedAt (envB.length + 1) b0 = true ∧ (∀ c ∈ envB, ClosWf tbl.code c) ∧
            EnvRel tbl envB be ∧ psub 1 (envB.map Clos.denot) b0 = b := by
    intro q u res hev; induction hev with
    | @var q i =>
      intro d; induction d using Nat.strongRecOn with | ind d ihd =>
      intro x u0 env e s hd hcu hcl hwf hden henv hst
      cases u0 with
      | var j => rcases hStepVar hd hcu hcl hwf hden henv hst with ⟨_, _, hr⟩ | ⟨x', u', env', a, hd', h1, h2, h3, h4, h5, h6⟩
                 · exact hr
                 · exact ihd _ hd' x' u' env' a s (Nat.le_refl _) h1 h2 h3 h4 h5 h6
      | lam _ | app _ _ => simp [psub] at hden
    | @lam_whnf b =>
      intro d; induction d using Nat.strongRecOn with | ind d ihd =>
      intro x u0 env e s hd hcu hcl hwf hden henv hst
      cases u0 with
      | var j => rcases hStepVar hd hcu hcl hwf hden henv hst with ⟨_, hveq, _⟩ | ⟨x', u', env', a, hd', h1, h2, h3, h4, h5, h6⟩
                 · cases hveq
                 · exact ihd _ hd' x' u' env' a s (Nat.le_refl _) h1 h2 h3 h4 h5 h6
      | lam b0 =>
        have hcs := hashSet_all hStates hst; unfold checkState at hcs
        obtain ⟨row, hrow, hlen, hall⟩ := henv; simp only [checkCode] at hcu
        cases hcx : tbl.code[x]? with | none => simp [hcx] at hcu | some ins => cases ins with
          | var _ | app _ _ => simp [hcx] at hcu
          | lam bx =>
            simp only [hcx] at hcu; simp only [hrow, hcx, Bool.false_eq_true, ↓reduceIte] at hcs; simp only [psub] at hden
            exact ⟨bx, e, b0, env, Std.HashSet.contains_iff_mem.mp hcs, hcu, hcl, hwf, ⟨row, hrow, hlen, hall⟩, lam.inj hden⟩
      | app _ _ => simp [psub] at hden
    | @lam_full b hb ihb =>
      intro d; induction d using Nat.strongRecOn with | ind d ihd =>
      intro x u0 env e s hd hcu hcl hwf hden henv hst
      cases u0 with
      | var j => rcases hStepVar hd hcu hcl hwf hden henv hst with ⟨_, hveq, _⟩ | ⟨x', u', env', a, hd', h1, h2, h3, h4, h5, h6⟩
                 · cases hveq
                 · exact ihd _ hd' x' u' env' a s (Nat.le_refl _) h1 h2 h3 h4 h5 h6
      | lam b0 =>
        have hcs := hashSet_all hStates hst; unfold checkState at hcs
        obtain ⟨row, hrow, hlen, hall⟩ := henv; simp only [checkCode] at hcu
        cases hcx : tbl.code[x]? with | none => simp [hcx] at hcu | some ins => cases ins with
          | var _ | app _ _ => simp [hcx] at hcu
          | lam bx =>
            simp only [hcx] at hcu; simp only [hrow, hcx, ↓reduceIte] at hcs
            cases hlu : lookupEnvId tbl (none :: row) with | none => simp [hlu] at hcs | some e' =>
              simp only [hlu] at hcs
              have henv' := EnvRel.liftCons ⟨row, hrow, hlen, hall⟩ hrow (lookupEnvId_sound hlu)
              have hwf' : ∀ c ∈ (.rigid 0 :: env.map Clos.liftC), ClosWf tbl.code c := fun c hc => by
                rcases List.mem_cons.mp hc with rfl | hm; exact .rigid 0
                obtain ⟨c0, h0, rfl⟩ := List.mem_map.mp hm; exact (hwf c0 h0).liftC
              have hmap : ∀ l : List Clos, (∀ c' ∈ l, ClosWf tbl.code c') →
                  (l.map Clos.liftC).map Clos.denot = (l.map Clos.denot).map (lift 0) := fun l hl => by
                induction l with | nil => rfl | cons y _ ihl =>
                  simp only [List.map_cons, (hl y (List.mem_cons_self ..)).denot_liftC,
                    ihl (fun z hz => hl z (List.mem_cons_of_mem _ hz))]
              have hcl' : Batch.closedAt (env.length + 1) b0 = true := hcl
              have hden' : psub 0 ((.rigid 0 :: env.map Clos.liftC).map Clos.denot) b0 = b := by
                simp only [List.map_cons, Clos.denot, hmap env hwf]
                rw [← psub_succ_eq_cons 0 (env.map Clos.denot) b0 (by simpa [Nat.add_comm] using hcl')]
                exact lam.inj hden
              exact ihb _ bx b0 (.rigid 0 :: env.map Clos.liftC) e' s (Nat.le_refl _) hcu
                (by simpa [Nat.add_comm] using hcl') hwf' hden' henv' (Std.HashSet.contains_iff_mem.mp hcs)
      | app _ _ => simp [psub] at hden
    | @app_beta q f a b res ef eb ihf ihb =>
      intro d; induction d using Nat.strongRecOn with | ind d ihd =>
      intro x u0 env e s hd hcu hcl hwf hden henv hst
      cases u0 with
      | var j => rcases hStepVar hd hcu hcl hwf hden henv hst with ⟨_, hveq, _⟩ | ⟨x', u', env', a', hd', h1, h2, h3, h4, h5, h6⟩
                 · cases hveq
                 · exact ihd _ hd' x' u' env' a' s (Nat.le_refl _) h1 h2 h3 h4 h5 h6
      | lam _ => simp [psub] at hden
      | app f0 a0 =>
        have hcs := hashSet_all hStates hst; unfold checkState at hcs
        obtain ⟨row, hrow, hlen, hall⟩ := henv; simp only [checkCode] at hcu
        cases hcx : tbl.code[x]? with | none => simp [hcx] at hcu | some ins => cases ins with
          | var _ | lam _ => simp [hcx] at hcu
          | app fx ax =>
            simp only [hcx, Bool.and_eq_true] at hcu; simp only [Batch.closedAt, Bool.and_eq_true] at hcl
            simp only [hrow, hcx, Bool.and_eq_true, Std.HashSet.contains_iff_mem] at hcs
            obtain ⟨hpop, hstF⟩ := hcs; simp only [psub] at hden
            have hff := (app.inj hden).1; have haa := (app.inj hden).2
            obtain ⟨bx, be, b0, envB, hretF, hcb0, hclb0, hwfB, henvB, hdenB⟩ :=
              ihf _ fx f0 env e ((ax, e, q) :: s.take (stack - 1)) (Nat.le_refl _) hcu.1 hcl.1 hwf hff ⟨row, hrow, hlen, hall⟩ hstF
            obtain ⟨ax', a', aq', _, heqS, hres⟩ := hJoinRet hretF hpop
            obtain ⟨h1, _⟩ := List.cons.inj heqS
            rcases Prod.mk.inj h1 with ⟨rfl, h1'⟩; rcases Prod.mk.inj h1' with ⟨rfl, rfl⟩
            obtain ⟨rowB, hrowB, hlenB, hallB⟩ := henvB
            unfold checkResume at hres; simp only [hrowB] at hres
            have hStep : ∃ (cNew : Clos) (e' : Nat), ClosWf tbl.code cNew ∧ cNew.denot = a ∧
                EnvRel tbl (cNew :: envB) e' ∧ (bx, e', q, s) ∈ tbl.states := by
              by_cases hfwd : forward = true ∧ ∃ i, tbl.code[ax]? = some (.var i)
              · obtain ⟨rfl, i, hca⟩ := hfwd; simp only [hca, hrow] at hres
                have ha0v : a0 = .var i := by
                  cases a0 with
                  | var j => simp only [checkCode, hca, Option.some.injEq, Instr.var.injEq, beq_iff_eq] at hcu; exact congrArg var hcu.2.symm
                  | lam _ | app _ _ => simp [checkCode, hca] at hcu
                subst ha0v; have hi : i < env.length := by simpa [Batch.closedAt] using hcl.2
                have hir : i < row.length := by omega
                rw [List.getElem?_eq_getElem hir] at hres
                cases hlu : lookupEnvId tbl (row[i] :: rowB) with | none => simp [hlu] at hres | some e' =>
                  simp only [hlu] at hres
                  refine ⟨env[i], e', hwf env[i] (List.getElem_mem hi), ?_,
                    ⟨row[i] :: rowB, lookupEnvId_sound hlu, by simp [hlenB], fun k h1 h2 => ?_⟩, Std.HashSet.contains_iff_mem.mp hres⟩
                  · simp only [psub, Nat.not_lt_zero, ↓reduceIte, Nat.sub_zero, List.getElem?_map,
                      List.getElem?_eq_getElem hi, Option.map_some, liftN] at haa; exact haa
                  · cases k with | zero => exact hall i hi hir | succ k => exact hallB k (Nat.lt_of_succ_lt_succ h1) (Nat.lt_of_succ_lt_succ h2)
              · have hno : (tbl.lifts.contains (some (ax, tbl.projHint[e]?.join), e) &&
                    match lookupEnvId tbl (some (ax, tbl.projHint[e]?.join) :: rowB) with
                    | some e' => tbl.states.contains (bx, e', q, s) | none => false) = true := by
                  cases hf : forward with
                  | false => rw [hf] at hres; exact hres
                  | true =>
                    rw [hf] at hres
                    cases hca : tbl.code[ax]? with
                    | none => rw [hca] at hres; exact hres
                    | some ins => cases ins with
                      | lam _ | app _ _ => rw [hca] at hres; exact hres
                      | var i => exact False.elim (hfwd ⟨hf, i, hca⟩)
                simp only [Bool.and_eq_true, Std.HashSet.contains_iff_mem] at hno
                obtain ⟨hlift, hlu⟩ := hno
                cases hlu' : lookupEnvId tbl (some (ax, tbl.projHint[e]?.join) :: rowB) with
                | none => simp [hlu'] at hlu
                | some e' =>
                  simp only [hlu'] at hlu
                  refine ⟨.thunk ax a0 env, e', .thunk hcu.2 hcl.2 hwf, by rw [Clos.denot_thunk]; exact haa,
                    ⟨some (ax, tbl.projHint[e]?.join) :: rowB, lookupEnvId_sound hlu', by simp [hlenB], fun k h1 h2 => ?_⟩,
                    Std.HashSet.contains_iff_mem.mp hlu⟩
                  cases k with | zero => exact .thunk hlift hrow hlen hall | succ k => exact hallB k (Nat.lt_of_succ_lt_succ h1) (Nat.lt_of_succ_lt_succ h2)
            obtain ⟨cNew, e', hwfN, hdenN, henvN, hstN⟩ := hStep
            have hdenSub : psub 0 ((cNew :: envB).map Clos.denot) b0 = subst 0 a b := by
              simp only [List.map_cons, hdenN, ← hdenB]
              exact (subst_psub 0 a (envB.map Clos.denot) b0 (by simpa [Nat.add_comm] using hclb0)).symm
            have hwfN' : ∀ c ∈ (cNew :: envB), ClosWf tbl.code c := fun c hc => by
              rcases List.mem_cons.mp hc with rfl | hm; exact hwfN; exact hwfB c hm
            exact ihb _ bx b0 (cNew :: envB) e' s (Nat.le_refl _) hcb0
              (by simpa [Nat.add_comm] using hclb0) hwfN' hdenSub henvN hstN
    | @app_neu q f a ef ea ihf iha =>
      intro d; induction d using Nat.strongRecOn with | ind d ihd =>
      intro x u0 env e s hd hcu hcl hwf hden henv hst
      cases u0 with
      | var j => rcases hStepVar hd hcu hcl hwf hden henv hst with ⟨_, hveq, _⟩ | ⟨x', u', env', a', hd', h1, h2, h3, h4, h5, h6⟩
                 · cases hveq
                 · exact ihd _ hd' x' u' env' a' s (Nat.le_refl _) h1 h2 h3 h4 h5 h6
      | lam _ => simp [psub] at hden
      | app f0 a0 =>
        have hcs := hashSet_all hStates hst; unfold checkState at hcs
        obtain ⟨row, hrow, hlen, hall⟩ := henv; simp only [checkCode] at hcu
        cases hcx : tbl.code[x]? with | none => simp [hcx] at hcu | some ins => cases ins with
          | var _ | lam _ => simp [hcx] at hcu
          | app fx ax =>
            simp only [hcx, Bool.and_eq_true] at hcu; simp only [Batch.closedAt, Bool.and_eq_true] at hcl
            simp only [hrow, hcx, Bool.and_eq_true, Std.HashSet.contains_iff_mem] at hcs
            obtain ⟨hpop, hstF⟩ := hcs; simp only [psub] at hden
            have hretF := ihf _ fx f0 env e ((ax, e, q) :: s.take (stack - 1)) (Nat.le_refl _)
              hcu.1 hcl.1 hwf (app.inj hden).1 ⟨row, hrow, hlen, hall⟩ hstF
            obtain ⟨ax', a', aq', _, heqS, hres⟩ := hJoinRet hretF hpop
            obtain ⟨h1, _⟩ := List.cons.inj heqS
            rcases Prod.mk.inj h1 with ⟨rfl, h1'⟩; rcases Prod.mk.inj h1' with ⟨rfl, rfl⟩
            exact iha _ ax a0 env e s (Nat.le_refl _) hcu.2 hcl.2 hwf (app.inj hden).2
              ⟨row, hrow, hlen, hall⟩ (Std.HashSet.contains_iff_mem.mp hres)
  intro hnf
  have ⟨hFull, ⟨r, hWhnf⟩, _⟩ := fullNorm_evalSpec (hasNormalForm_fullNorm hnf)
  have hEnvRel0 : EnvRel tbl [] 0 := ⟨[], hEnv0, rfl, fun _ h1 _ => False.elim (Nat.not_lt_zero _ h1)⟩
  have hden0 : psub 0 (([] : List Clos).map Clos.denot) t = t := psub_nil 0 t hClosed
  cases full with
  | true => exact hNoEmptyRet (hEval hFull 0 root t [] 0 [] (Nat.le_refl _) hCode hClosed (fun _ h => by cases h) hden0 hEnvRel0 hInit)
  | false =>
    have hR := hEval hWhnf 0 root t [] 0 [] (Nat.le_refl _) hCode hClosed (fun _ h => by cases h) hden0 hEnvRel0 hInit
    cases r with | none => exact hNoEmptyRet hR | some _ => obtain ⟨_, _, _, _, hmem, _⟩ := hR; exact hNoEmptyRet hmem

-- ============================================================================
-- Part 4: Untrusted Deterministic Builder `buildCtlTable` (Fuel-Bounded)
-- ============================================================================

def compileAux : Term → Array Instr → Nat × Array Instr
  | .var i, acc => (acc.size, acc.push (.var i))
  | .lam b, acc => let idx := acc.size; let (bi, a2) := compileAux b (acc.push (.var 0)); (idx, a2.set! idx (.lam bi))
  | .app f a, acc => let idx := acc.size; let (fi, a2) := compileAux f (acc.push (.var 0)); let (ai, a3) := compileAux a a2; (idx, a3.set! idx (.app fi ai))

structure BuildSt where
  envs : Array (List Bind)
  envMap : Std.HashMap (List Bind) Nat
  projCache : Std.HashMap (Nat × Nat) (Option Nat)
  states : Std.HashSet StateKey
  queue : Array StateKey
  qHead : Nat
  lifts : Std.HashSet (Bind × Nat)
  reads : Std.HashSet (Bind × Bool × Stack)
  pops : Std.HashSet (Stack × Stack)
  returns : Std.HashSet (Stack × RetVal)
  liftsByBind : Std.HashMap Bind (List Nat)
  readsByBind : Std.HashMap Bind (List (Bool × Stack))
  popsByStack : Std.HashMap Stack (List Stack)
  retsByStack : Std.HashMap Stack (List RetVal)
  work : Nat
  aborted : Bool

def BuildSt.intern (limit : Nat) (st : BuildSt) (row : List Bind) : Nat × BuildSt :=
  match st.envMap[row]? with
  | some id => (id, st)
  | none => if st.envs.size >= limit then (0, { st with aborted := true })
            else let id := st.envs.size; (id, { st with envs := st.envs.push row, envMap := st.envMap.insert row id })

def BuildSt.project (limit : Nat) : Nat → Option Nat → BuildSt → Option Nat × BuildSt
  | _, none, st => (none, st) | _, some 0, st => (some 0, st) | 0, some _, st => (none, st)
  | d + 1, some i, st =>
    match st.projCache[(i, d + 1)]? with
    | some r => (r, st)
    | none =>
      let (newRow, st1) := (st.envs[i]?.getD []).foldl (fun (acc, s) b => match b with
        | none => (none :: acc, s)
        | some (x, a) => let (pa, s') := BuildSt.project limit d a s; (some (x, pa) :: acc, s')) ([], st)
      let (id, st2) := st1.intern limit newRow.reverse
      (some id, { st2 with projCache := st2.projCache.insert (i, d + 1) (some id) })

def BuildSt.reach (limit : Nat) (st : BuildSt) (key : StateKey) : BuildSt :=
  if st.aborted then st else
    let w := st.work + 1
    if w > 40 * limit then { st with work := w, aborted := true }
    else if st.states.contains key then { st with work := w }
    else if st.states.size >= limit then { st with work := w, aborted := true }
    else { st with work := w, states := st.states.insert key, queue := st.queue.push key }

def BuildSt.resume (code : Array Instr) (depth limit : Nat) (forward : Bool)
    (val : RetVal) (frame : Frame) (parent : Stack) (st : BuildSt) : BuildSt :=
  if st.aborted then st else
  let (x, a, q) := frame
  match val with
  | none => st.reach limit (x, a, true, parent)
  | some (body, e) =>
    let rowE := st.envs[e]?.getD []
    match forward, code[x]? with
    | true, some (.var i) =>
      let (e', st1) := st.intern limit ((st.envs[a]?.getD [])[i]?.getD none :: rowE)
      st1.reach limit (body, e', q, parent)
    | _, _ =>
      let (pa, st1) := BuildSt.project limit (depth - 1) (some a) st
      if st1.aborted then st1 else
      let binding : Bind := some (x, pa)
      let st2 := if st1.lifts.contains (binding, a) then st1 else
        let s := { st1 with lifts := st1.lifts.insert (binding, a), liftsByBind := st1.liftsByBind.insert binding (a :: st1.liftsByBind.getD binding []) }
        (s.readsByBind.getD binding []).foldl (fun acc (mode, tail) => acc.reach limit (x, a, mode, tail)) s
      let (e', st3) := st2.intern limit (binding :: rowE)
      st3.reach limit (body, e', q, parent)

def BuildSt.finish (code : Array Instr) (depth limit : Nat) (forward : Bool)
    (val : RetVal) (s : Stack) (st : BuildSt) : BuildSt :=
  if st.aborted then st else
  match s with
  | [] => { st with aborted := true }
  | frame :: _ =>
    if st.returns.contains (s, val) then st else
      let st1 := { st with returns := st.returns.insert (s, val), retsByStack := st.retsByStack.insert s (val :: st.retsByStack.getD s []) }
      (st1.popsByStack.getD s []).foldl (fun acc par => acc.resume code depth limit forward val frame par) st1

def buildLoop (code : Array Instr) (stack depth limit : Nat) (forward : Bool) : Nat → BuildSt → BuildSt
  | 0, st => { st with aborted := true }
  | fuel + 1, st =>
    if st.aborted then st
    else if h : st.qHead < st.queue.size then
      let (x, e, q, s) := st.queue[st.qHead]
      let st := { st with qHead := st.qHead + 1 }
      let stNext := match code[x]? with
        | some (.var i) =>
          match (st.envs[e]?.getD [])[i]?.getD none with
          | none => st.finish code depth limit forward none s
          | some (bx, pa) =>
            let b : Bind := some (bx, pa)
            if st.reads.contains (b, q, s) then st else
              let st1 := { st with reads := st.reads.insert (b, q, s), readsByBind := st.readsByBind.insert b ((q, s) :: st.readsByBind.getD b []) }
              (st1.liftsByBind.getD b []).foldl (fun acc actual => acc.reach limit (bx, actual, q, s)) st1
        | some (.lam bx) =>
          if q then let (e', st1) := st.intern limit (none :: st.envs[e]?.getD []); st1.reach limit (bx, e', true, s)
          else st.finish code depth limit forward (some (bx, e)) s
        | some (.app fx ax) =>
          let sNew : Stack := (ax, e, q) :: s.take (stack - 1)
          let st1 := if st.pops.contains (sNew, s) then st else
            let s1 := { st with pops := st.pops.insert (sNew, s), popsByStack := st.popsByStack.insert sNew (s :: st.popsByStack.getD sNew []) }
            (s1.retsByStack.getD sNew []).foldl (fun acc v => acc.resume code depth limit forward v (ax, e, q) s) s1
          st1.reach limit (fx, e, false, sNew)
        | none => { st with aborted := true }
      buildLoop code stack depth limit forward fuel stNext
    else st

def buildCtlTable (t : Term) (full : Bool) (stack depth : Nat) (forward : Bool) (limit : Nat) :
    Option (Nat × CtlTable) := do
  guard (1 ≤ stack && stack ≤ 8 && 1 ≤ depth && depth ≤ 8 && 1 ≤ limit && limit ≤ 200000)
  let (root, code) := compileAux t #[]
  let initSt : BuildSt := {
    envs := #[[]], envMap := ({} : Std.HashMap (List Bind) Nat).insert [] 0,
    projCache := {}, states := {}, queue := #[], qHead := 0,
    lifts := {}, reads := {}, pops := {}, returns := {},
    liftsByBind := {}, readsByBind := {}, popsByStack := {}, retsByStack := {},
    work := 0, aborted := false }
  let stF := buildLoop code stack depth limit forward (limit + 1) (initSt.reach limit (root, 0, full, []))
  guard (!stF.aborted)
  let projHint := Array.ofFn (n := stF.envs.size) fun i => match i.val with
    | 0 => some 0 | k => if depth == 1 then none else stF.projCache[(k, depth - 1)]?.join
  return (root, {
    code := code, envs := stF.envs, envMap := stF.envMap, projHint := projHint,
    states := stF.states, lifts := stF.lifts, reads := stF.reads, pops := stF.pops, returns := stF.returns,
    liftsByBind := stF.liftsByBind, popsByStack := stF.popsByStack })

-- ============================================================================
-- Part 5: Verifier Entry Points, Wire Parsers, Strict `audit`, and `#guard`
-- ============================================================================

def parseOptPath (s : String) : Option Path := if s == "-" then some [] else parsePath s
def parseBitBool : String → Option Bool | "0" => some false | "1" => some true | _ => none

def verifyCtlCore (t : Term) (pre : List Path) (req : Path) (full : Bool)
    (stack depth : Nat) (forward : Bool) (limit : Nat) : Option (PLift (¬ HasNormalForm t)) := do
  let ⟨u, hw⟩ ← walk t pre
  let b ← Limb.Routes.selectTerm u req
  let ⟨_, hneed⟩ ← Limb.Routes.needs b u
  let w := wrap (if full then Batch.freeDepth b else 0) b
  let (root, tbl) ← buildCtlTable w full stack depth forward limit
  if hchk : checkCtlTable tbl root w full forward stack then
    return ⟨backwards hw (Limb.Routes.required hneed fun hnb => checkCtlTable_sound hchk (hasNormalForm_wrap hnb))⟩
  else none

/-- Term-level entry point reusable directly by `BlcVerify.lean` for tag `BCTL`. -/
def verifyCtlTerm (t : Term) (args : List String) : Option (PLift (¬ HasNormalForm t)) :=
  match args with
  | [preS, reqS, fullS, stkS, depS, fwdS, limS] => do
    verifyCtlCore t (← parseSteps preS) (← parseOptPath reqS) (← parseBitBool fullS)
      (← stkS.toNat?) (← depS.toNat?) (← parseBitBool fwdS) (← limS.toNat?)
  | _ => none

/-- Verify a LID line `K <lid> <pre|-> <req|-> <0|1> <stack> <depth> <0|1> <limit>`. -/
def checkLine (line : String) : Option {n : Nat // ∃ t, readLid n = some t ∧ ¬ HasNormalForm t} := do
  match line.trimAscii.toString.splitOn " " with
  | "K" :: ns :: rest =>
    let n ← ns.toNat?
    match dec : readLid n with | none => none | some t => let ⟨h⟩ ← verifyCtlTerm t rest; return ⟨n, t, dec, h⟩
  | _ => none

/-- Verify a BLC line `BCTL <bits> <pre|-> <req|-> <0|1> <stack> <depth> <0|1> <limit>`. -/
def verifyBlcCtlLine (dec : String → Option Term) (line : String) : Option Term :=
  match line.trimAscii.toString.splitOn " " with
  | "BCTL" :: bits :: rest => match dec bits with
    | none => none | some t => match verifyCtlTerm t rest with | some _ => some t | none => none
  | _ => none

theorem verifyBlcCtlLine_sound {dec : String → Option Term} {line : String} {t : Term}
    (h : verifyBlcCtlLine dec line = some t) : ¬ HasNormalForm t := by
  unfold verifyBlcCtlLine at h
  cases hsp : line.trimAscii.toString.splitOn " " with
  | nil => rw [hsp] at h; cases h
  | cons tag tl =>
    rw [hsp] at h
    by_cases htag : tag = "BCTL"
    · subst htag
      cases tl with | nil => cases h | cons bits rest =>
        cases hd : dec bits with
        | none => simp [hd] at h
        | some t' =>
          cases hv : verifyCtlTerm t' rest with
          | none => simp [hd, hv] at h
          | some pf => simp [hd, hv] at h; subst h; exact pf.down
    · cases tl with
      | nil => simp at h
      | cons bits rest => simp [htag] at h

private def localCountOnes : List Char → Nat → Option (Nat × List Char)
  | '1' :: cs, acc => localCountOnes cs (acc + 1) | '0' :: cs, acc => some (acc, cs) | _, _ => none

private def localParseBlcAux : Nat → List Char → Nat → Option (Term × List Char)
  | 0, _, _ => none
  | fuel + 1, '0' :: '0' :: cs, depth => do let (b, r) ← localParseBlcAux fuel cs (depth + 1); return (.lam b, r)
  | fuel + 1, '0' :: '1' :: cs, depth => do let (f, m) ← localParseBlcAux fuel cs depth; let (a, r) ← localParseBlcAux fuel m depth; return (.app f a, r)
  | _ + 1, '1' :: cs, depth => do let (idx, r) ← localCountOnes cs 0; guard (idx < depth); return (.var idx, r)
  | _, _, _ => none

private def localParseBlc (bits : String) : Option Term := do
  let cs := bits.toList; let (t, r) ← localParseBlcAux (cs.length + 1) cs 0; guard r.isEmpty; return t

#guard (verifyBlcCtlLine localParseBlc "BCTL 0100011010000110000110000101100000111110110 - - 1 1 3 1 6000").isSome
#guard (verifyBlcCtlLine localParseBlc "BCTL 0010 - - 1 1 3 1 6000").isNone
#guard (verifyBlcCtlLine localParseBlc "BCTL 0000110 - - 1 1 3 1 6000").isNone
#guard (verifyBlcCtlLine localParseBlc "BCTL 0100100010 - - 1 1 3 1 6000").isNone
#guard (verifyBlcCtlLine localParseBlc "BCTL 0100100010 - - 0 1 3 1 6000").isNone
#guard (checkLine "K 0 - - 1 1 3 1 6000").isNone
#guard (checkLine "K 21185 - - 1 1 3 1 6000").isNone

def audit (stream : IO.FS.Stream) (expected : Nat) : IO Unit := do
  if expected == 0 then throw (IO.userError "CTL audit requires expected > 0")
  let mut prev : Option Nat := none
  let mut count := 0
  repeat
    let line ← stream.getLine
    if line.isEmpty then break
    if line.trimAscii.isEmpty then continue
    count := count + 1
    let some ⟨lid, _⟩ := checkLine line | throw (IO.userError s!"CTL certificate rejected at line {count}")
    if let some p := prev then
      if lid == p then throw (IO.userError s!"Duplicate CTL LID {lid} at line {count}")
      if lid < p then throw (IO.userError s!"Unsorted CTL LID {lid} after {p} at line {count}")
    unless count ≤ expected do throw (IO.userError s!"CTL count exceeded {expected} at line {count}")
    prev := some lid
  unless count == expected do throw (IO.userError s!"Expected {expected} CTL certs, read {count}")
  IO.println s!"Verified {count} CTL divergences"

end Limb.Theory.Ctl
