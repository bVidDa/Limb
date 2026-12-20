import Verify
import Height
import Recurrence
import Theory.KrivineParam
import Theory.Closures
import Theory.WordMachinesCore
import Theory.DecoratedChurch

/-!
`KrivinePds.lean` — O(log n)-lookup Abstract Krivine Pushdown System (`BPDS`).

100% pure-β, sound for BOTH `λK` and `λI` via `KrivineParam.KMove` (`kmove_chain`).
Uses a pure binary radix trie (`NMap α`) giving genuine O(log n) lookup in the Lean 4
kernel (not O(n) `Array.getElem` traversal), sorted linear-time `listSubSorted` for
`lamReach` propagation, and early-exit `sortedMem`/`sortedPairMem`/`sortedPopFind`.

Zero Mathlib, zero `sorry`, zero `axiom`, zero `partial`, zero `unsafe`,
zero `native_decide`, zero `ofReduceBool`, standard Lean axioms only.
-/
namespace Limb.Theory.KrivinePds
open Limb.Trap Limb.Trap.Term Limb.Height Limb.Recurrence Limb.Verify
open Limb.Theory.KrivineParam (RClose KMove kmove_chain head_applyArgs)
open Limb.Theory.Closures (EnvT pushT up plug identityPlug liftPlug enter)
open Limb.Theory.WordMachines (applyArgs)
open Limb.Theory.DecoratedChurch (parseBlc)

-- Section 1: Pure O(log n) Binary Trie (`NMap`) & Sorted-List Helpers

/-- Pure binary trie with genuine O(log n) lookup in the Lean 4 kernel. -/
inductive NMap (α : Type) where
  | empty
  | node (val : Option α) (left right : NMap α)

def NMap.getGo : NMap α → Nat → Nat → Option α
  | .empty, _, _ => none
  | _, _, 0 => none
  | .node v _ _, 0, _ + 1 => v
  | .node _ l r, n + 1, fuel + 1 =>
    if (n + 1) % 2 == 0 then l.getGo ((n + 1) / 2 - 1) fuel else r.getGo ((n + 1) / 2) fuel

def NMap.get (m : NMap α) (n : Nat) : Option α := m.getGo n 24

def NMap.setGo : NMap α → Nat → α → Nat → NMap α
  | m, _, _, 0 => m
  | .empty, 0, x, _ + 1 => .node (some x) .empty .empty
  | .empty, n + 1, x, fuel + 1 =>
    if (n + 1) % 2 == 0 then .node none (NMap.setGo .empty ((n + 1) / 2 - 1) x fuel) .empty
    else .node none .empty (NMap.setGo .empty ((n + 1) / 2) x fuel)
  | .node _ l r, 0, x, _ + 1 => .node (some x) l r
  | .node v l r, n + 1, x, fuel + 1 =>
    if (n + 1) % 2 == 0 then .node v (l.setGo ((n + 1) / 2 - 1) x fuel) r
    else .node v l (r.setGo ((n + 1) / 2) x fuel)

def NMap.set (m : NMap α) (n : Nat) (x : α) : NMap α := m.setGo n x 24

def NMap.ofListGo : List α → Nat → NMap α → NMap α
  | [], _, m => m
  | x :: xs, i, m => NMap.ofListGo xs (i + 1) (m.set i x)

def NMap.ofList (xs : List α) : NMap α := NMap.ofListGo xs 0 .empty

def NMap.getList (m : NMap (List β)) (i : Nat) : List β := (m.get i).getD []

def listGetOpt : List α → Nat → Option α
  | [], _ => none
  | x :: _, 0 => some x
  | _ :: xs, n + 1 => listGetOpt xs n

theorem listGetOpt_some {xs : List α} {k : Nat} {v : α} (h : listGetOpt xs k = some v) :
    ∃ (hk : k < xs.length), xs[k] = v := by
  induction xs generalizing k with
  | nil => cases h
  | cons x xs ih =>
    cases k with
    | zero => simp [listGetOpt] at h; exact ⟨Nat.zero_lt_succ _, h⟩
    | succ k' => obtain ⟨hk, heq⟩ := ih h; exact ⟨Nat.succ_lt_succ hk, heq⟩

theorem listGetOpt_eq {xs : List α} {k : Nat} (hk : k < xs.length) :
    listGetOpt xs k = some xs[k] := by
  induction xs generalizing k with
  | nil => simp at hk
  | cons _ _ ih =>
    cases k with
    | zero => rfl
    | succ k' => exact ih (by simpa using hk)

def sortedMem (x : Nat) : List Nat → Bool
  | [] => false
  | y :: ys => if x == y then true else if x < y then false else sortedMem x ys

theorem sortedMem_mem : ∀ {x : Nat} {ys : List Nat}, sortedMem x ys = true → x ∈ ys
  | _, [], h => by cases h
  | _, _ :: _, h => by
    simp only [sortedMem] at h
    split at h
    · exact List.mem_cons.mpr (.inl (beq_iff_eq.mp ‹_›))
    · split at h
      · cases h
      · exact List.mem_cons.mpr (.inr (sortedMem_mem h))

def sortedPairMem (p : Nat × Nat) : List (Nat × Nat) → Bool
  | [] => false
  | q :: qs =>
    if p == q then true
    else if p.1 < q.1 || (p.1 == q.1 && p.2 < q.2) then false
    else sortedPairMem p qs

theorem sortedPairMem_mem : ∀ {p : Nat × Nat} {qs : List (Nat × Nat)},
    sortedPairMem p qs = true → p ∈ qs
  | _, [], h => by cases h
  | _, _ :: _, h => by
    simp only [sortedPairMem] at h
    split at h
    · exact List.mem_cons.mpr (.inl (beq_iff_eq.mp ‹_›))
    · split at h
      · cases h
      · exact List.mem_cons.mpr (.inr (sortedPairMem_mem h))

def sortedPopFind (atrid : Nat) : List (Nat × Nat) → Option Nat
  | [] => none
  | (a, b) :: rest =>
    if atrid == a then some b else if atrid < a then none else sortedPopFind atrid rest

def listSubSorted : List Nat → List Nat → Bool
  | [], _ => true
  | _ :: _, [] => false
  | x :: xs, y :: ys =>
    if x == y then listSubSorted xs ys
    else if y < x then listSubSorted (x :: xs) ys
    else false

theorem listSubSorted_mem : ∀ {sub sup : List Nat}, listSubSorted sub sup = true →
    ∀ {x : Nat}, x ∈ sub → x ∈ sup
  | [], _, _, _, hx => by cases hx
  | _ :: _, [], h, _, _ => by cases h
  | _ :: _, _ :: _, h, _, hx => by
    simp only [listSubSorted] at h
    split at h
    · have h' := beq_iff_eq.mp ‹_›; subst h'
      rcases List.mem_cons.mp hx with rfl | hxs
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (listSubSorted_mem h hxs)
    · split at h
      · exact List.mem_cons_of_mem _ (listSubSorted_mem h hx)
      · cases h

def zipCheck (f : α → β → Bool) : List α → List β → Bool
  | [], [] => true
  | x :: xs, y :: ys => f x y && zipCheck f xs ys
  | _, _ => false

theorem zipCheck_sound {f : α → β → Bool} : ∀ {xs : List α} {ys : List β},
    zipCheck f xs ys = true → xs.length = ys.length ∧ ∀ j (hj : j < xs.length) (hj' : j < ys.length), f xs[j] ys[j] = true
  | [], [], _ => ⟨rfl, fun _ hj => by simp at hj⟩
  | _ :: _, _ :: _, h => by
    simp only [zipCheck, Bool.and_eq_true] at h
    obtain ⟨hlen, hrest⟩ := zipCheck_sound h.2
    refine ⟨by simp [hlen], fun j hj hj' => ?_⟩
    cases j with
    | zero => exact h.1
    | succ j' => exact hrest j' (by simpa using hj) (by simpa using hj')
  | [], _ :: _, h | _ :: _, [], h => by cases h

-- Section 2: Certificate Types & O(log n) Verifier

inductive PNode where
  | var (idx : Nat)
  | lam (body : Nat) (bmap : List (Option Nat))
  | app (f : Nat) (fmap : List Nat) (a : Nat) (amap : List Nat)
  deriving DecidableEq

structure PDSCert where
  asts : List Term
  fvs : List (List Nat)
  ops : List PNode
  root : Nat
  rootCid : Nat
  clos : List (Nat × List Nat)
  cloTr : List Nat
  cloState : List Nat
  pool : List (List Nat)
  numStates : Nat
  eps : List (List Nat)
  trans : List (List (Nat × Nat))
  lamReach : List (List Nat)
  appNext : List (Nat × Nat)
  lamFree : List (Option Nat)
  lamPops : List (List (Nat × Nat))

structure PDSMap where
  astsM : NMap Term
  fvsM : NMap (List Nat)
  opsM : NMap PNode
  closM : NMap (Nat × List Nat)
  cloTrM : NMap Nat
  cloStateM : NMap Nat
  poolM : NMap (List Nat)
  epsM : NMap (List Nat)
  transM : NMap (List (Nat × Nat))
  lrM : NMap (List Nat)
  appNextM : NMap (Nat × Nat)
  lamFreeM : NMap (Option Nat)
  lamPopsM : NMap (List (Nat × Nat))
  root : Nat
  rootCid : Nat
  numNodes : Nat
  numClos : Nat
  numStates : Nat

def PDSCert.toMap (c : PDSCert) : PDSMap :=
  { astsM := NMap.ofList c.asts, fvsM := NMap.ofList c.fvs, opsM := NMap.ofList c.ops
    closM := NMap.ofList c.clos, cloTrM := NMap.ofList c.cloTr, cloStateM := NMap.ofList c.cloState
    poolM := NMap.ofList c.pool, epsM := NMap.ofList c.eps, transM := NMap.ofList c.trans
    lrM := NMap.ofList c.lamReach, appNextM := NMap.ofList c.appNext
    lamFreeM := NMap.ofList c.lamFree, lamPopsM := NMap.ofList c.lamPops
    root := c.root, rootCid := c.rootCid
    numNodes := c.asts.length, numClos := c.clos.length, numStates := c.numStates }

def astSize : Term → Nat
  | .var _ => 1
  | .lam b => 1 + astSize b
  | .app f a => 1 + astSize f + astSize a

def epsOrEq (m : PDSMap) (u v : Nat) : Bool :=
  u == v || sortedMem v (m.epsM.getList u)

def checkNode (m : PDSMap) (nid : Nat) : Bool :=
  match m.astsM.get nid, m.fvsM.get nid, m.opsM.get nid with
  | some (.var i), some [v], some (.var i') => i == i' && v == i
  | some (.lam b), some fv, some (.lam bid bmap) =>
    bid < m.numNodes &&
    match m.astsM.get bid, m.fvsM.get bid with
    | some bt, some bfv =>
      bt == b &&
      zipCheck (fun bm v => match bm with
        | none => v == 0
        | some k => v > 0 && listGetOpt fv k == some (v - 1)) bmap bfv
    | _, _ => false
  | some (.app f a), some fv, some (.app fid fmap aid amap) =>
    fid < m.numNodes && aid < m.numNodes &&
    match m.astsM.get fid, m.fvsM.get fid, m.astsM.get aid, m.fvsM.get aid with
    | some ft, some ffv, some at', some afv =>
      ft == f && at' == a &&
      zipCheck (fun k v => listGetOpt fv k == some v) fmap ffv &&
      zipCheck (fun k v => listGetOpt fv k == some v) amap afv
    | _, _, _, _ => false
  | _, _, _ => false

def envMatchesApp (parentEnv : List Nat) (map : List Nat) (childEnv : List Nat) : Bool :=
  zipCheck (fun k v => listGetOpt parentEnv k == some v) map childEnv

def envMatchesLam (parentEnv : List Nat) (bmap : List (Option Nat)) (argTr : Nat) (childEnv : List Nat) : Bool :=
  zipCheck (fun bm v => match bm with
    | none => v == argTr
    | some k => listGetOpt parentEnv k == some v) bmap childEnv

def checkClo (m : PDSMap) (cid : Nat) : Bool :=
  match m.closM.get cid, m.cloStateM.get cid with
  | some (nid, env), some s =>
    nid < m.numNodes && s < m.numStates &&
    match m.fvsM.get nid, m.opsM.get nid with
    | some fv, some op =>
      env.length == fv.length &&
      match op with
      | .app fid fmap aid amap =>
        match m.appNextM.get cid with
        | some (fcid, acid) =>
          fcid < m.numClos && acid < m.numClos &&
          match m.closM.get fcid, m.closM.get acid, m.cloTrM.get acid, m.cloStateM.get fcid with
          | some (fnid, fenv), some (anid, aenv), some atrid, some fs =>
            fnid == fid && anid == aid && fs < m.numStates &&
            envMatchesApp env fmap fenv &&
            envMatchesApp env amap aenv &&
            atrid > 0 &&
            sortedMem acid (m.poolM.getList atrid) &&
            sortedPairMem (atrid, s) (m.transM.getList fs)
          | _, _, _, _ => false
        | none => false
      | .var _ =>
        match env with
        | [tr] =>
          tr > 0 &&
          (m.poolM.getList tr).all fun vcid =>
            vcid < m.numClos &&
            match m.cloStateM.get vcid with
            | some vs => vs < m.numStates && epsOrEq m vs s
            | none => false
        | _ => false
      | .lam _ _ => sortedMem cid (m.lrM.getList s)
    | _, _ => false
  | _, _ => false

def checkLamTarget (m : PDSMap) (bid : Nat) (bmap : List (Option Nat)) (env : List Nat)
    (argTr targetS : Nat) (bcid : Nat) : Bool :=
  bcid < m.numClos &&
  match m.closM.get bcid, m.cloStateM.get bcid with
  | some (bnid, benv), some bs =>
    bnid == bid && bs < m.numStates &&
    envMatchesLam env bmap argTr benv &&
    epsOrEq m bs targetS
  | _, _ => false

def checkNFA (m : PDSMap) : Bool :=
  let states := List.range m.numStates
  states.all (fun u =>
    let lru := m.lrM.getList u
    (m.epsM.getList u).all (fun v =>
      v < m.numStates && listSubSorted lru (m.lrM.getList v))) &&
  (m.lrM.getList 0).all (fun lcid =>
    lcid < m.numClos &&
    match m.closM.get lcid with
    | some (nid, env) =>
      match m.opsM.get nid, m.lamFreeM.get lcid with
      | some (.lam bid bmap), some (some bcid) => checkLamTarget m bid bmap env 0 0 bcid
      | _, _ => false
    | none => false) &&
  states.all (fun u =>
    let lru := m.lrM.getList u
    (m.transM.getList u).all (fun (atrid, s2) =>
      s2 < m.numStates &&
      lru.all (fun lcid =>
        lcid < m.numClos &&
        match m.closM.get lcid with
        | some (nid, env) =>
          match m.opsM.get nid, sortedPopFind atrid (m.lamPopsM.getList lcid) with
          | some (.lam bid bmap), some bcid => checkLamTarget m bid bmap env atrid s2 bcid
          | _, _ => false
        | none => false)))

def checkMap (t : Term) (m : PDSMap) : Bool :=
  m.numNodes > 0 && m.numClos > 0 && m.numStates > 0 &&
  m.root < m.numNodes && m.rootCid < m.numClos &&
  (match m.astsM.get m.root, m.fvsM.get m.root with
   | some rt, some [] => rt == t
   | _, _ => false) &&
  (match m.closM.get m.rootCid, m.cloStateM.get m.rootCid with
   | some (rn, []), some rs => rn == m.root && rs < m.numStates && epsOrEq m rs 0
   | _, _ => false) &&
  (List.range m.numNodes).all (checkNode m) &&
  (List.range m.numClos).all (checkClo m) &&
  checkNFA m

def checkPDS (t : Term) (c : PDSCert) : Bool := checkMap t c.toMap

-- Section 3: Direct-ε Soundness Proof on `PDSMap` (zero `NMap.set` lemmas!)

section Soundness

def InTr (m : PDSMap) : Nat → Nat → Term → Prop
  | 0, tr, _ => tr = 0
  | k + 1, tr, t =>
    tr = 0 ∨
    ∃ (cid nid : Nat) (env fv : List Nat) (ast : Term) (ρ : EnvT),
      cid < m.numClos ∧ nid < m.numNodes ∧
      m.closM.get cid = some (nid, env) ∧
      m.astsM.get nid = some ast ∧
      m.fvsM.get nid = some fv ∧
      env.length = fv.length ∧
      cid ∈ m.poolM.getList tr ∧
      t = plug ρ ast ∧
      ∀ j (hj : j < fv.length) (hj' : j < env.length), InTr m k env[j] (ρ fv[j])

def InClo (m : PDSMap) (cid k : Nat) (t : Term) : Prop :=
  ∃ (nid : Nat) (env fv : List Nat) (ast : Term) (ρ : EnvT),
    cid < m.numClos ∧ nid < m.numNodes ∧
    m.closM.get cid = some (nid, env) ∧
    m.astsM.get nid = some ast ∧
    m.fvsM.get nid = some fv ∧
    env.length = fv.length ∧
    t = plug ρ ast ∧
    ∀ j (hj : j < fv.length) (hj' : j < env.length), InTr m k env[j] (ρ fv[j])

theorem InTr.free {m : PDSMap} {k : Nat} {t : Term} : InTr m k 0 t := by
  cases k with | zero => rfl | succ _ => exact .inl rfl

theorem InTr.ofClo {m : PDSMap} {tr cid k : Nat} {t : Term}
    (hmem : cid ∈ m.poolM.getList tr) (hclo : InClo m cid k t) :
    InTr m (k + 1) tr t := by
  obtain ⟨nid, env, fv, ast, ρ, h0, h1, h2, h3, h4, h5, rfl, h6⟩ := hclo
  exact .inr ⟨cid, nid, env, fv, ast, ρ, h0, h1, h2, h3, h4, h5, hmem, rfl, h6⟩

theorem InTr.mono {m : PDSMap} : ∀ {k1 k2 tr t}, k1 ≤ k2 → InTr m k1 tr t → InTr m k2 tr t
  | 0, _, _, _, _, h => by rw [InTr] at h; subst h; exact InTr.free
  | _ + 1, 0, _, _, _, _ => by omega
  | _ + 1, _ + 1, _, _, _, .inl rfl => .inl rfl
  | _ + 1, _ + 1, _, _, hle, .inr ⟨cid, nid, env, fv, ast, ρ, h0, h1, h2, h3, h4, h5, h6, rfl, h7⟩ =>
    .inr ⟨cid, nid, env, fv, ast, ρ, h0, h1, h2, h3, h4, h5, h6, rfl,
      fun j hj hj' => InTr.mono (by omega) (h7 j hj hj')⟩

theorem InTr.lift0 {m : PDSMap} : ∀ {k tr t}, InTr m k tr t → ∀ d, InTr m k tr (lift d t)
  | 0, _, _, h, _ => h
  | _ + 1, _, _, .inl rfl, _ => .inl rfl
  | _ + 1, _, _, .inr ⟨cid, nid, env, fv, ast, ρ, h0, h1, h2, h3, h4, h5, h6, rfl, h7⟩, d =>
    .inr ⟨cid, nid, env, fv, ast, lift d ∘ ρ, h0, h1, h2, h3, h4, h5, h6, liftPlug _ d ρ,
      fun j hj hj' => InTr.lift0 (h7 j hj hj') d⟩

inductive AccStk (m : PDSMap) : Nat → List Term → Prop where
  | nil : AccStk m 0 []
  | eps {u v : Nat} {stk : List Term}
      (hu : u < m.numStates) (h : v ∈ m.epsM.getList u) :
      AccStk m v stk → AccStk m u stk
  | cons {u v tr k : Nat} {a : Term} {stk : List Term}
      (hu : u < m.numStates) (htr : (tr, v) ∈ m.transM.getList u)
      (ha : InTr m k tr a) : AccStk m v stk → AccStk m u (a :: stk)

theorem AccStk.ofEpsOrEq {m : PDSMap} {u v : Nat} {stk : List Term}
    (hu : u < m.numStates) (h : epsOrEq m u v = true) (hacc : AccStk m v stk) :
    AccStk m u stk := by
  unfold epsOrEq at h
  simp only [Bool.or_eq_true, beq_iff_eq] at h
  rcases h with rfl | he
  · exact hacc
  · exact .eps hu (sortedMem_mem he) hacc

theorem lam_reach_unfold {m : PDSMap}
    (hprop : ∀ u, u < m.numStates → ∀ v ∈ m.epsM.getList u,
      v < m.numStates ∧ ∀ l ∈ m.lrM.getList u, l ∈ m.lrM.getList v)
    {lcid s : Nat} {stk : List Term} (hacc : AccStk m s stk) (hr : lcid ∈ m.lrM.getList s) :
    (stk = [] ∧ lcid ∈ m.lrM.getList 0) ∨
    (∃ u s2 atrid ka a rest,
      u < m.numStates ∧ stk = a :: rest ∧
      lcid ∈ m.lrM.getList u ∧
      (atrid, s2) ∈ m.transM.getList u ∧
      InTr m ka atrid a ∧ AccStk m s2 rest) := by
  induction hacc with
  | nil => exact .inl ⟨rfl, hr⟩
  | @eps u v _ hu he _ ih => exact ih ((hprop u hu v he).2 lcid hr)
  | @cons u v tr k a rest hu htr ha hrest _ => exact .inr ⟨u, v, tr, k, a, rest, hu, rfl, hr, htr, ha, hrest⟩

structure ValidCfg (m : PDSMap) where
  cid  : Nat
  s    : Nat
  k    : Nat
  t    : Term
  stk  : List Term
  hclo : InClo m cid k t
  hst  : m.cloStateM.get cid = some s
  hs   : s < m.numStates
  hacc : AccStk m s stk

theorem exists_max_rank {n : Nat} {P : Fin n → Nat → Prop}
    (h : ∀ i, ∃ k, P i k) : ∃ M, ∀ i, ∃ k ≤ M, P i k := by
  induction n with
  | zero => exact ⟨0, fun i => Fin.elim0 i⟩
  | succ k ih =>
    obtain ⟨M, hM⟩ := ih (fun i => h i.castSucc)
    obtain ⟨km, hkm⟩ := h (Fin.last k)
    refine ⟨max M km, fun i => ?_⟩
    by_cases hl : i.val < k
    · obtain ⟨j, hle, hp⟩ := hM ⟨i.val, hl⟩
      exact ⟨j, Nat.le_trans hle (Nat.le_max_left _ _), hp⟩
    · have : i = Fin.last k := Fin.ext (by simp [Fin.last]; have := i.isLt; omega)
      subst this; exact ⟨km, Nat.le_max_right _ _, hkm⟩

theorem mkSubClo {m : PDSMap} {scid snid k : Nat}
    {env fv sfv smap senv : List Nat} {ρ : EnvT} {st : Term}
    (hsc : scid < m.numClos) (hsn : snid < m.numNodes)
    (hcs : m.closM.get scid = some (snid, senv))
    (has : m.astsM.get snid = some st) (hfs : m.fvsM.get snid = some sfv)
    (_hlen : env.length = fv.length)
    (henv : ∀ j (hj : j < fv.length) (hj' : j < env.length), InTr m k env[j] (ρ fv[j]))
    (hmap : zipCheck (fun kk v => listGetOpt fv kk == some v) smap sfv = true)
    (henvm : envMatchesApp env smap senv = true) :
    InClo m scid k (plug ρ st) := by
  obtain ⟨hmsz, hmall⟩ := zipCheck_sound hmap
  obtain ⟨hesz, heall⟩ := zipCheck_sound henvm
  refine ⟨snid, senv, sfv, st, ρ, hsc, hsn, hcs, has, hfs, by omega, rfl, fun j hj hj' => ?_⟩
  have hjm : j < smap.length := by omega
  have h1 := hmall j hjm hj
  have h2 := heall j hjm hj'
  simp only [beq_iff_eq] at h1 h2
  obtain ⟨hkk_fv, hkk_eq⟩ := listGetOpt_some h1
  obtain ⟨hkk_env, hkk_e⟩ := listGetOpt_some h2
  have ht := henv smap[j] hkk_fv hkk_env
  rwa [hkk_eq, hkk_e] at ht

theorem mkLamBodyClo {m : PDSMap} {bid bcid argTr : Nat}
    {env fv bfv : List Nat} {bmap : List (Option Nat)} {benv : List Nat} {ρ' : EnvT} {b : Term}
    (hbc : bcid < m.numClos) (hbn : bid < m.numNodes)
    (hcb : m.closM.get bcid = some (bid, benv))
    (hab : m.astsM.get bid = some b) (hfb : m.fvsM.get bid = some bfv)
    (_hlen : env.length = fv.length)
    (hbmap : zipCheck (fun bm v => match bm with
      | none => v == 0
      | some kk => v > 0 && listGetOpt fv kk == some (v - 1)) bmap bfv = true)
    (heok : envMatchesLam env bmap argTr benv = true)
    (harg : ∃ ka, InTr m ka argTr (ρ' 0))
    (hrest : ∀ kk (hkk : kk < fv.length) (hkk' : kk < env.length), ∃ k', InTr m k' env[kk] (ρ' (fv[kk] + 1))) :
    ∃ kb, InClo m bcid kb (plug ρ' b) := by
  obtain ⟨hbmsz, hbmall⟩ := zipCheck_sound hbmap
  obtain ⟨hesz, heall⟩ := zipCheck_sound heok
  have hslot : ∀ j : Fin bfv.length, ∃ k', InTr m k' (benv[j.val]'(by omega)) (ρ' bfv[j.val]) := by
    intro ⟨j, hj⟩
    have hjm : j < bmap.length := by omega
    have hjb : j < benv.length := by omega
    have hm := hbmall j hjm hj; have hej := heall j hjm hjb
    cases hmj : bmap[j] with
    | none =>
      simp only [hmj, beq_iff_eq] at hm hej
      obtain ⟨ka, hka⟩ := harg; exact ⟨ka, by simpa [hm, hej] using hka⟩
    | some kk =>
      simp only [hmj, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hm hej
      obtain ⟨hvpos, hkk_fv_opt⟩ := hm
      obtain ⟨hkk_fv, hkk_eq⟩ := listGetOpt_some hkk_fv_opt
      obtain ⟨hkk_env, hkk_e⟩ := listGetOpt_some hej
      obtain ⟨k', hk'⟩ := hrest kk hkk_fv hkk_env
      refine ⟨k', ?_⟩
      have hv_eq : fv[kk] + 1 = bfv[j] := by omega
      simpa [hv_eq, hkk_e] using hk'
  obtain ⟨M, hM⟩ := exists_max_rank hslot
  refine ⟨M, bid, benv, bfv, b, ρ', hbc, hbn, hcb, hab, hfb, by omega, rfl, fun j hj hj' => ?_⟩
  obtain ⟨k', hle, ht⟩ := hM ⟨j, hj⟩
  exact InTr.mono hle ht

theorem pds_progress {m : PDSMap}
    (hnodes : ∀ nid, nid < m.numNodes → checkNode m nid = true)
    (hclos  : ∀ cid, cid < m.numClos → checkClo m cid = true)
    (hnfa   : checkNFA m = true)
    (cfg : ValidCfg m) :
    ∃ cfg' : ValidCfg m, RClose KMove true (applyArgs cfg.t cfg.stk) (applyArgs cfg'.t cfg'.stk) := by
  unfold checkNFA at hnfa
  simp only [Bool.and_eq_true] at hnfa
  obtain ⟨⟨hnfa_eps, hnfa_free⟩, hnfa_pop⟩ := hnfa
  have hprop : ∀ u, u < m.numStates → ∀ v ∈ m.epsM.getList u,
      v < m.numStates ∧ ∀ l ∈ m.lrM.getList u, l ∈ m.lrM.getList v := by
    intro u hu v hv
    have hu_all := (List.all_eq_true.mp hnfa_eps) u (List.mem_range.mpr hu)
    have hv_ok := (List.all_eq_true.mp hu_all) v hv
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hv_ok
    exact ⟨hv_ok.1, fun l hl => listSubSorted_mem hv_ok.2 hl⟩
  suffices ∀ k sz (cid nid s ck : Nat) (env fv : List Nat) (ast : Term) (ρ : EnvT) (stk : List Term),
      ck ≤ k → astSize ast ≤ sz →
      cid < m.numClos → nid < m.numNodes →
      m.closM.get cid = some (nid, env) →
      m.astsM.get nid = some ast →
      m.fvsM.get nid = some fv →
      env.length = fv.length →
      (∀ j (hj : j < fv.length) (hj' : j < env.length), InTr m ck env[j] (ρ fv[j])) →
      m.cloStateM.get cid = some s → s < m.numStates → AccStk m s stk →
      ∃ cfg' : ValidCfg m, RClose KMove true (applyArgs (plug ρ ast) stk) (applyArgs cfg'.t cfg'.stk) by
    obtain ⟨cid, s, k, t, stk, ⟨nid, env, fv, ast, ρ, hcl, hn, hc, ha, hf, hlen, rfl, henv⟩, hst, hs, hacc⟩ := cfg
    exact this k (astSize ast) cid nid s k env fv ast ρ stk (Nat.le_refl _) (Nat.le_refl _)
      hcl hn hc ha hf hlen henv hst hs hacc
  intro k; induction k using Nat.strongRecOn with | ind k ihk =>
  intro sz; induction sz using Nat.strongRecOn with | ind sz ihsz =>
  intro cid nid s ck env fv ast ρ stk hk hsz hcid hnid hclo_g hast_g hfvs_g hlen henv hst_g hs_lt hacc
  have hck := hclos cid hcid; have hnd := hnodes nid hnid
  unfold checkClo at hck
  rw [hclo_g, hst_g] at hck; dsimp only at hck
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hck
  obtain ⟨⟨_, _⟩, hck⟩ := hck
  rw [hfvs_g] at hck
  unfold checkNode at hnd
  rw [hast_g, hfvs_g] at hnd
  cases hop : m.opsM.get nid with
  | none => rw [hop] at hck; cases hck
  | some op =>
    rw [hop] at hck hnd; dsimp only at hck hnd
    simp only [Bool.and_eq_true, beq_iff_eq] at hck
    obtain ⟨_, hbody⟩ := hck
    cases ast with
    | var i =>
      cases op with
      | lam _ _ | app _ _ _ _ => simp at hnd
      | var i' =>
        cases fv with
        | nil => simp at hnd
        | cons v fv' =>
          cases fv' with
          | cons _ _ => simp at hnd
          | nil =>
            simp only [Bool.and_eq_true, beq_iff_eq] at hnd
            obtain ⟨_, rfl⟩ := hnd
            cases env with
            | nil => simp at hlen
            | cons tr env' =>
              cases env' with
              | cons _ _ => simp at hlen
              | nil =>
                simp only [Bool.and_eq_true, decide_eq_true_eq] at hbody
                obtain ⟨_, hpool_all⟩ := hbody
                have hintr := henv 0 (by simp) (by simp)
                cases ck with
                | zero => rw [InTr] at hintr; simp at hintr; omega
                | succ ck' =>
                  rcases hintr with hzero | ⟨vcid, vnid, venv, vfv, vast, ρv, hvc_lt, hvn_lt, hvc_g, hva_g, hvf_g, hvlen, hpmem, hv_eq, hvenv⟩
                  · simp at hzero; omega
                  · have hvc_ok := (List.all_eq_true.mp hpool_all) vcid hpmem
                    simp only [Bool.and_eq_true, decide_eq_true_eq] at hvc_ok
                    obtain ⟨_, hvs_ok⟩ := hvc_ok
                    cases hvst : m.cloStateM.get vcid with
                    | none => rw [hvst] at hvs_ok; cases hvs_ok
                    | some vs =>
                      rw [hvst] at hvs_ok
                      simp only [Bool.and_eq_true, decide_eq_true_eq] at hvs_ok
                      obtain ⟨hvs_lt, heps⟩ := hvs_ok
                      have hacc' := AccStk.ofEpsOrEq hvs_lt heps hacc
                      change ∃ cfg' : ValidCfg m, RClose KMove true (applyArgs (ρ v) stk) (applyArgs cfg'.t cfg'.stk)
                      simp only [List.getElem_cons_zero] at hv_eq
                      rw [hv_eq]
                      exact ihk ck' (by omega) (astSize vast) vcid vnid vs ck' venv vfv vast ρv stk
                        (Nat.le_refl _) (Nat.le_refl _) hvc_lt hvn_lt hvc_g hva_g hvf_g hvlen hvenv hvst hvs_lt hacc'
    | app f a =>
      cases op with
      | var _ | lam _ _ => simp at hnd
      | app fid fmap aid amap =>
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hnd
        obtain ⟨⟨hfid, haid⟩, hnd⟩ := hnd
        cases hfa : m.astsM.get fid with
        | none => rw [hfa] at hnd; simp at hnd
        | some ft =>
          cases hff : m.fvsM.get fid with
          | none => rw [hfa, hff] at hnd; simp at hnd
          | some ffv =>
            cases haa : m.astsM.get aid with
            | none => rw [hfa, hff, haa] at hnd; simp at hnd
            | some at' =>
              cases haf : m.fvsM.get aid with
              | none => rw [hfa, hff, haa, haf] at hnd; simp at hnd
              | some afv =>
                rw [hfa, hff, haa, haf] at hnd; dsimp only at hnd
                simp only [Bool.and_eq_true, beq_iff_eq] at hnd
                obtain ⟨⟨⟨rfl, rfl⟩, hfmap⟩, hamap⟩ := hnd
                cases hnx : m.appNextM.get cid with
                | none => rw [hnx] at hbody; simp at hbody
                | some pair =>
                  obtain ⟨fcid, acid⟩ := pair; rw [hnx] at hbody; dsimp only at hbody
                  simp only [Bool.and_eq_true, decide_eq_true_eq] at hbody
                  obtain ⟨⟨hfc, hac⟩, hbody⟩ := hbody
                  cases hfcg : m.closM.get fcid with
                  | none => rw [hfcg] at hbody; simp at hbody
                  | some fpair =>
                    obtain ⟨fnid, fenv⟩ := fpair
                    cases hacg : m.closM.get acid with
                    | none => rw [hfcg, hacg] at hbody; simp at hbody
                    | some apair =>
                      obtain ⟨anid, aenv⟩ := apair
                      cases hatr : m.cloTrM.get acid with
                      | none => rw [hfcg, hacg, hatr] at hbody; simp at hbody
                      | some atrid =>
                        cases hfst : m.cloStateM.get fcid with
                        | none => rw [hfcg, hacg, hatr, hfst] at hbody; simp at hbody
                        | some fs =>
                          rw [hfcg, hacg, hatr, hfst] at hbody; dsimp only at hbody
                          simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hbody
                          obtain ⟨⟨⟨⟨⟨⟨⟨rfl, rfl⟩, hfs_lt⟩, hfe_ok⟩, hae_ok⟩, _⟩, hpool_a⟩, htrans_f⟩ := hbody
                          have hclo_f := mkSubClo hfc hfid hfcg hfa hff hlen henv hfmap hfe_ok
                          have hclo_a := mkSubClo hac haid hacg haa haf hlen henv hamap hae_ok
                          have htr_a := InTr.ofClo (sortedMem_mem hpool_a) hclo_a
                          have hacc_f : AccStk m fs (plug ρ at' :: stk) :=
                            .cons hfs_lt (sortedPairMem_mem htrans_f) htr_a hacc
                          have hsz_f : astSize ft < sz := by rw [astSize] at hsz; omega
                          obtain ⟨fn', fe', fv', ft', ρ', _, _, hcg', hag', hfg', hlg', _, _⟩ := hclo_f
                          have := Option.some.inj (hcg'.symm.trans hfcg); cases this
                          have := Option.some.inj (hag'.symm.trans hfa); subst this
                          have := Option.some.inj (hfg'.symm.trans hff); subst this
                          have he_f : ∀ j (hj : j < fv'.length) (hj' : j < fenv.length), InTr m ck fenv[j] (ρ fv'[j]) := by
                            obtain ⟨hmsz, hmall⟩ := zipCheck_sound hfmap
                            obtain ⟨hesz, heall⟩ := zipCheck_sound hfe_ok
                            intro j hj hj'
                            have hjm : j < fmap.length := by omega
                            have h1 := hmall j hjm hj; have h2 := heall j hjm hj'
                            simp only [beq_iff_eq] at h1 h2
                            obtain ⟨hkk_fv, hkk_eq⟩ := listGetOpt_some h1
                            obtain ⟨hkk_env, hkk_e⟩ := listGetOpt_some h2
                            have ht := henv fmap[j] hkk_fv hkk_env
                            rwa [hkk_eq, hkk_e] at ht
                          exact ihsz (astSize ft') hsz_f fcid fnid fs ck fenv fv' ft' ρ (plug ρ at' :: stk)
                            hk (Nat.le_refl _) hfc hfid hfcg hfa hff hlg' he_f hfst hfs_lt hacc_f
    | lam b =>
      cases op with
      | var _ | app _ _ _ _ => simp at hnd
      | lam bid bmap =>
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hnd
        obtain ⟨hbid, hnd⟩ := hnd
        cases hba : m.astsM.get bid with
        | none => rw [hba] at hnd; simp at hnd
        | some bt =>
          cases hbf : m.fvsM.get bid with
          | none => rw [hba, hbf] at hnd; simp at hnd
          | some bfv =>
            rw [hba, hbf] at hnd; dsimp only at hnd
            simp only [Bool.and_eq_true, beq_iff_eq] at hnd
            obtain ⟨rfl, hbmap⟩ := hnd
            rcases lam_reach_unfold hprop hacc (sortedMem_mem hbody) with
              ⟨rfl, hr0⟩ | ⟨u, s2, atrid, ka, a, rest, hu, rfl, hru, htru, ha, hrest_acc⟩
            · have hf0 := (List.all_eq_true.mp hnfa_free) cid hr0
              simp only [Bool.and_eq_true, decide_eq_true_eq] at hf0
              have hf0 := hf0.2
              simp only [hclo_g, hop] at hf0
              cases hlf : m.lamFreeM.get cid with
              | none => rw [hlf] at hf0; simp at hf0
              | some opt =>
                cases opt with
                | none => rw [hlf] at hf0; simp at hf0
                | some bcid =>
                  rw [hlf] at hf0; unfold checkLamTarget at hf0
                  simp only [Bool.and_eq_true, decide_eq_true_eq] at hf0
                  obtain ⟨hbc_lt, hf0⟩ := hf0
                  cases hcb : m.closM.get bcid with
                  | none => rw [hcb] at hf0; simp at hf0
                  | some bpair =>
                    obtain ⟨bnid, benv⟩ := bpair
                    cases hbst : m.cloStateM.get bcid with
                    | none => rw [hcb, hbst] at hf0; simp at hf0
                    | some bs =>
                      rw [hcb, hbst] at hf0; dsimp only at hf0
                      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hf0
                      obtain ⟨⟨⟨rfl, hbs_lt⟩, heok⟩, heps0⟩ := hf0
                      obtain ⟨kb, hclo_b⟩ := mkLamBodyClo hbc_lt hbid hcb hba hbf hlen hbmap heok
                        (ρ' := up ρ) ⟨0, InTr.free⟩ (fun kk hkk hkk' => ⟨ck, (henv kk hkk hkk').lift0 0⟩)
                      exact ⟨⟨bcid, bs, kb, plug (up ρ) bt, [], hclo_b, hbst, hbs_lt, AccStk.ofEpsOrEq hbs_lt heps0 .nil⟩, .single .lam⟩
            · have hu_all := (List.all_eq_true.mp hnfa_pop) u (List.mem_range.mpr hu)
              have ht_ok := (List.all_eq_true.mp hu_all) (atrid, s2) htru
              simp only [Bool.and_eq_true, decide_eq_true_eq] at ht_ok
              have hp_ok := (List.all_eq_true.mp ht_ok.2) cid hru
              simp only [Bool.and_eq_true, decide_eq_true_eq] at hp_ok
              have hp_ok := hp_ok.2
              simp only [hclo_g, hop] at hp_ok
              cases hfp : sortedPopFind atrid (m.lamPopsM.getList cid) with
              | none => rw [hfp] at hp_ok; cases hp_ok
              | some bcid =>
                rw [hfp] at hp_ok; unfold checkLamTarget at hp_ok
                simp only [Bool.and_eq_true, decide_eq_true_eq] at hp_ok
                obtain ⟨hbc_lt, hp_ok⟩ := hp_ok
                cases hcb : m.closM.get bcid with
                | none => rw [hcb] at hp_ok; cases hp_ok
                | some bpair =>
                  obtain ⟨bnid, benv⟩ := bpair
                  cases hbst : m.cloStateM.get bcid with
                  | none => rw [hcb, hbst] at hp_ok; cases hp_ok
                  | some bs =>
                    rw [hcb, hbst] at hp_ok; dsimp only at hp_ok
                    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hp_ok
                    obtain ⟨⟨⟨rfl, hbs_lt⟩, heok⟩, heps_s2⟩ := hp_ok
                    obtain ⟨kb, hclo_b⟩ := mkLamBodyClo hbc_lt hbid hcb hba hbf hlen hbmap heok
                      (ρ' := pushT a ρ) ⟨ka, ha⟩ (fun kk hkk hkk' => ⟨ck, henv kk hkk hkk'⟩)
                    have hstep : Head (app (lam (plug (up ρ) bt)) a) (plug (pushT a ρ) bt) := by
                      rw [← enter a bt ρ]; exact .root
                    have hhead_args : RClose Head true
                        (applyArgs (plug ρ (lam bt)) (a :: rest))
                        (applyArgs (plug (pushT a ρ) bt) rest) :=
                      head_applyArgs (.single hstep) rest
                    exact ⟨⟨bcid, bs, kb, plug (pushT a ρ) bt, rest, hclo_b, hbst, hbs_lt, AccStk.ofEpsOrEq hbs_lt heps_s2 hrest_acc⟩,
                      hhead_args.map KMove.head⟩

theorem checkMap_sound {t0 : Term} {m : PDSMap} (hchk : checkMap t0 m = true) : ¬ HasNormalForm t0 := by
  unfold checkMap at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨_, hcm⟩, _⟩, hrlt⟩, hrclt⟩, hrt⟩, hrc⟩, hnodes_all⟩, hclos_all⟩, hnfa⟩ := hchk
  cases hrg : m.astsM.get m.root with
  | none => rw [hrg] at hrt; cases hrt
  | some rt =>
    cases hrfv : m.fvsM.get m.root with
    | none => rw [hrg, hrfv] at hrt; cases hrt
    | some fv =>
      cases fv with
      | cons _ _ => rw [hrg, hrfv] at hrt; cases hrt
      | nil =>
        rw [hrg, hrfv] at hrt; simp only [beq_iff_eq] at hrt; subst hrt
        cases hrcg : m.closM.get m.rootCid with
        | none => rw [hrcg] at hrc; cases hrc
        | some rpair =>
          obtain ⟨rn, renv⟩ := rpair
          cases renv with
          | cons _ _ => rw [hrcg] at hrc; cases hrc
          | nil =>
            cases hrst : m.cloStateM.get m.rootCid with
            | none => rw [hrcg, hrst] at hrc; cases hrc
            | some rs =>
              rw [hrcg, hrst] at hrc; dsimp only at hrc
              simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hrc
              obtain ⟨⟨rfl, hrs_lt⟩, heps0⟩ := hrc
              have hclo0 : InClo m m.rootCid 0 rt :=
                ⟨m.root, [], [], rt, var, hrclt, hrlt, hrcg, hrg, hrfv, rfl, (identityPlug rt).symm,
                  fun _ hj => by simp at hj⟩
              have hacc0 : AccStk m rs [] := AccStk.ofEpsOrEq hrs_lt heps0 .nil
              exact kmove_chain (fun cfg : ValidCfg m => applyArgs cfg.t cfg.stk)
                (pds_progress
                  (fun nid hn => (List.all_eq_true.mp hnodes_all) nid (List.mem_range.mpr hn))
                  (fun cid hc => (List.all_eq_true.mp hclos_all) cid (List.mem_range.mpr hc))
                  hnfa)
                ⟨m.rootCid, rs, 0, rt, [], hclo0, hrst, hrs_lt, hacc0⟩

theorem checkPDS_sound {t : Term} {c : PDSCert} (hchk : checkPDS t c = true) : ¬ HasNormalForm t :=
  checkMap_sound hchk

end Soundness

-- Section 4: Wire Parser & Soundness (`BPDS`)

def parseOpenBlcAux : List Char → Nat → Option (Term × List Char)
  | _, 0 => none
  | '0' :: '0' :: rest, fuel + 1 => (parseOpenBlcAux rest fuel).map fun (b, r) => (.lam b, r)
  | '0' :: '1' :: rest, fuel + 1 => do
    let (f, r1) ← parseOpenBlcAux rest fuel
    let (a, r2) ← parseOpenBlcAux r1 fuel
    return (.app f a, r2)
  | '1' :: rest, _ + 1 =>
    let rec countOnes (acc : Nat) : List Char → Option (Nat × List Char)
      | '1' :: cs => countOnes (acc + 1) cs
      | '0' :: cs => some (acc, cs)
      | _ => none
    (countOnes 0 rest).map fun (idx, rem) => (.var idx, rem)
  | _, _ => none

def parseOpenBlc (s : String) : Option Term :=
  let cs := s.toList
  match parseOpenBlcAux cs (cs.length + 1) with | some (t, []) => some t | _ => none

def parseNatList (s : String) : Option (List Nat) :=
  if s == "." then some [] else (s.splitOn ",").mapM String.toNat?

def parseOptNat (s : String) : Option (Option Nat) :=
  if s == "-" then some none else s.toNat?.map some

def parseOptNatList (s : String) : Option (List (Option Nat)) :=
  if s == "." then some [] else (s.splitOn ",").mapM parseOptNat

def parsePair (s : String) : Option (Nat × Nat) :=
  match s.splitOn "." with | [a, b] => do return (← a.toNat?, ← b.toNat?) | _ => none

def parsePairList (s : String) : Option (List (Nat × Nat)) :=
  if s == "." then some [] else (s.splitOn ",").mapM parsePair

def parsePNode (s : String) : Option PNode :=
  if s.startsWith "v" then ((s.drop 1).toString.toNat?).map PNode.var
  else if s.startsWith "l" then
    match (s.drop 1).toString.splitOn ":" with
    | [bidS, bmS] => do return PNode.lam (← bidS.toNat?) (← parseOptNatList bmS)
    | _ => none
  else if s.startsWith "a" then
    match (s.drop 1).toString.splitOn ":" with
    | [fidS, fmS, aidS, amS] => do
      return PNode.app (← fidS.toNat?) (← parseNatList fmS) (← aidS.toNat?) (← parseNatList amS)
    | _ => none
  else none

def parseCloEntry (s : String) : Option (Nat × List Nat) :=
  match s.splitOn ":" with | [nidS, envS] => do return (← nidS.toNat?, ← parseNatList envS) | _ => none

def splitSemi (s : String) : List String := if s == "." then [] else s.splitOn ";"

def parsePdsCert (rest : List String) : Option PDSCert :=
  match rest with
  | [astsS, fvsS, opsS, rootS, rootCidS, closS, cloTrS, cloStS, poolS, nStatesS,
     epsS, transS, lrS, appNS, lamFS, lamPS] => do
    return {
      asts      := ← (splitSemi astsS).mapM parseOpenBlc
      fvs       := ← (splitSemi fvsS).mapM parseNatList
      ops       := ← (splitSemi opsS).mapM parsePNode
      root      := ← rootS.toNat?
      rootCid   := ← rootCidS.toNat?
      clos      := ← (splitSemi closS).mapM parseCloEntry
      cloTr     := ← parseNatList cloTrS
      cloState  := ← parseNatList cloStS
      pool      := ← (splitSemi poolS).mapM parseNatList
      numStates := ← nStatesS.toNat?
      eps       := ← (splitSemi epsS).mapM parseNatList
      trans     := ← (splitSemi transS).mapM parsePairList
      lamReach  := ← (splitSemi lrS).mapM parseNatList
      appNext   := ← (splitSemi appNS).mapM parsePair
      lamFree   := ← parseOptNatList lamFS
      lamPops   := ← (splitSemi lamPS).mapM parsePairList }
  | _ => none

/-- Wire format:
    `BPDS <term_blc> <asts> <fvs> <ops> <root> <rootCid> <clos> <cloTr> <cloState> <pool> <numStates> <eps> <trans> <lamReach> <appNext> <lamFree> <lamPops>`. -/
def verifyKrivinePdsTerm (t : Term) (rest : List String) : Bool :=
  match parsePdsCert rest with | none => false | some c => checkPDS t c

theorem verifyKrivinePdsTerm_sound {t : Term} {rest : List String}
    (hv : verifyKrivinePdsTerm t rest = true) : ¬ HasNormalForm t := by
  unfold verifyKrivinePdsTerm at hv
  cases hp : parsePdsCert rest with
  | none => simp [hp] at hv
  | some c => simp only [hp] at hv; exact checkPDS_sound hv

def verifyBlcKrivinePdsLine (args : List String) : Bool :=
  match args with
  | "BPDS" :: bits :: rest =>
    match parseBlc bits with | none => false | some t => verifyKrivinePdsTerm t rest
  | _ => false

theorem verifyBlcKrivinePdsLine_sound {args : List String}
    (hv : verifyBlcKrivinePdsLine args = true) :
    ∃ bits rest t, args = "BPDS" :: bits :: rest ∧ parseBlc bits = some t ∧ ¬ HasNormalForm t := by
  unfold verifyBlcKrivinePdsLine at hv
  split at hv
  · rename_i bits rest
    cases hp : parseBlc bits with
    | none => simp [hp] at hv
    | some t => simp only [hp] at hv; exact ⟨bits, rest, t, rfl, hp, verifyKrivinePdsTerm_sound hv⟩
  · cases hv

end Limb.Theory.KrivinePds
