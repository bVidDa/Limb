import Std.Data.HashMap
import Routes
import Theory.DecoratedChurch

/-!
Proof-carrying hash-consed DAG verifier for Isolated-Stack Pumps (`BIP`).
Runs `start` weak-head beta steps to `(L, a1 :: rest)`, drops `rest` to isolate `T := app L a1`,
runs `period > 0` pure weak-head beta steps with zero stack underflow back to `(L, a1 :: rest')`
with `rest'.length = growth`, and closes via `Limb.Routes.grows` + `Limb.Trap.backwards`.
Zero `sorry`, zero extra axioms, zero `unsafe`; all `Prop` invariants erase at runtime.
-/
namespace Limb.Theory.IsolatedPump
open Limb.Trap Limb.Trap.Term
open Limb.Theory.DecoratedChurch (parseBlc)

def freeDepth : Term → Nat
  | var i => i + 1
  | lam b => freeDepth b - 1
  | app f a => Nat.max (freeDepth f) (freeDepth a)

theorem lift_of_freeDepth_le {t : Term} {cut : Nat} (h : freeDepth t ≤ cut) : lift cut t = t := by
  induction t generalizing cut with
  | var i => simp only [freeDepth] at h; simp [lift, show i < cut by omega]
  | lam b ih => simp only [freeDepth] at h; exact congrArg lam (ih (by omega))
  | app f a il ir => simp only [freeDepth, Nat.max_le] at h; exact app_eq (il h.1) (ir h.2)
theorem subst_of_freeDepth_le {t : Term} {k : Nat} {u : Term} (h : freeDepth t ≤ k) :
    subst k u t = t := by
  induction t generalizing k u with
  | var i => simp only [freeDepth] at h; simp [subst, show i < k by omega]
  | lam b ih => simp only [freeDepth] at h; exact congrArg lam (ih (by omega))
  | app f a il ir => simp only [freeDepth, Nat.max_le] at h; exact app_eq (il h.1) (ir h.2)
def applyStack (h : Term) : List Term → Term
  | [] => h
  | a :: rest => applyStack (app h a) rest
theorem spine_left {f a u : Term} (h : Limb.Routes.spine (app f a) u = true) :
    Limb.Routes.spine f u = true := by
  induction u with
  | var _ | lam _ => simp [Limb.Routes.spine] at h
  | app g b ihg _ =>
    simp only [Limb.Routes.spine, Bool.or_eq_true, decide_eq_true_eq] at h ⊢
    rcases h with heq | hr
    · right; cases heq; cases f <;> simp [Limb.Routes.spine]
    · right; exact ihg hr
theorem spine_applyStack (t : Term) (stk : List Term) :
    Limb.Routes.spine t (applyStack t stk) = true := by
  induction stk generalizing t with
  | nil => cases t <;> simp [applyStack, Limb.Routes.spine]
  | cons a rest ih => exact spine_left (ih (app t a))
theorem head_applyStack {f g : Term} (h : Limb.Height.Head f g) (stk : List Term) :
    Limb.Height.Head (applyStack f stk) (applyStack g stk) := by
  induction stk generalizing f g with
  | nil => exact h
  | cons a rest ih => exact ih (.left h)
inductive DNode where
  | var (i : Nat) | lam (b : Nat) | app (f a : Nat)
  deriving BEq, Hashable, DecidableEq
structure DEntry where
  node : DNode
  fdepth : Nat
  val : Term
def EntryOk (es : Array DEntry) (i : Nat) (hi : i < es.size) : Prop :=
  es[i].fdepth = freeDepth es[i].val ∧
  match es[i].node with
  | DNode.var k => es[i].val = Term.var k
  | DNode.lam b => ∃ hb : b < i, es[i].val = Term.lam es[b].val
  | DNode.app f a => ∃ hf : f < i, ∃ ha : a < i, es[i].val = Term.app es[f].val es[a].val
structure Dag where
  entries : Array DEntry
  rev : Std.HashMap DNode Nat
  betaMemo : Std.HashMap (Nat × Nat) Nat
  substMemo : Std.HashMap (Nat × Nat × Nat) Nat
  inv_node : ∀ i (hi : i < entries.size), EntryOk entries i hi
  inv_beta : ∀ l a r, betaMemo[(l, a)]? = some r →
    ∃ hl : l < entries.size, ∃ ha : a < entries.size, ∃ hr : r < entries.size,
      ∃ b, entries[l].val = Term.lam b ∧ entries[r].val = subst 0 entries[a].val b
  inv_subst : ∀ k a b r, substMemo[(k, a, b)]? = some r →
    ∃ ha : a < entries.size, ∃ hb : b < entries.size, ∃ hr : r < entries.size,
      entries[r].val = subst k entries[a].val entries[b].val
def Dag.empty : Dag where
  entries := #[]; rev := {}; betaMemo := {}; substMemo := {}
  inv_node := fun _ hi => False.elim (Nat.not_lt_zero _ hi)
  inv_beta := fun _ _ _ h => by simp at h
  inv_subst := fun _ _ _ _ h => by simp at h
structure DagExt (d1 d2 : Dag) : Prop where
  le : d1.entries.size ≤ d2.entries.size
  get : ∀ i (hi : i < d1.entries.size), d2.entries[i]'(Nat.lt_of_lt_of_le hi le) = d1.entries[i]
theorem DagExt.refl (d : Dag) : DagExt d d := ⟨Nat.le_refl _, fun _ _ => rfl⟩
theorem DagExt.trans {d1 d2 d3 : Dag} (h1 : DagExt d1 d2) (h2 : DagExt d2 d3) : DagExt d1 d3 :=
  ⟨Nat.le_trans h1.le h2.le, fun i hi => by rw [h2.get i (Nat.lt_of_lt_of_le hi h1.le), h1.get i hi]⟩
structure DagRes (d : Dag) (target : Term) where
  id : Nat
  dag : Dag
  lt : id < dag.entries.size
  val_eq : dag.entries[id].val = target
  ext : DagExt d dag

def Dag.pushEntry (d : Dag) (e : DEntry)
    (hok : e.fdepth = freeDepth e.val ∧
      match e.node with
      | DNode.var k => e.val = Term.var k
      | DNode.lam b => ∃ hb : b < d.entries.size, e.val = Term.lam d.entries[b].val
      | DNode.app f a => ∃ hf : f < d.entries.size, ∃ ha : a < d.entries.size,
          e.val = Term.app d.entries[f].val d.entries[a].val) : DagRes d e.val :=
  let id := d.entries.size
  let entries' := d.entries.push e
  let hsz : entries'.size = id + 1 := Array.size_push ..
  let hget_old : ∀ j (hj : j < id), entries'[j]'(by omega) = d.entries[j] :=
    fun j hj => Array.getElem_push_lt hj
  let hget_new : entries'[id]'(by omega) = e := by simp [entries', id]
  let d' : Dag := {
    entries := entries', rev := d.rev.insert e.node id,
    betaMemo := d.betaMemo, substMemo := d.substMemo,
    inv_node := fun i hi => by
      by_cases hlt : i < id
      · have h := d.inv_node i hlt; unfold EntryOk at h ⊢; rw [hget_old i hlt]; refine ⟨h.1, ?_⟩
        cases hnode : d.entries[i].node with
        | var k => rw [hnode] at h; exact h.2
        | lam b => rw [hnode] at h; obtain ⟨hb, hv⟩ := h.2; exact ⟨hb, by rw [hget_old b (Nat.lt_trans hb hlt)]; exact hv⟩
        | app f a => rw [hnode] at h; obtain ⟨hf, ha, hv⟩ := h.2
                     exact ⟨hf, ha, by rw [hget_old f (Nat.lt_trans hf hlt), hget_old a (Nat.lt_trans ha hlt)]; exact hv⟩
      · have heq : i = id := by omega
        subst heq; unfold EntryOk; rw [hget_new]; refine ⟨hok.1, ?_⟩
        cases hnode : e.node with
        | var k => rw [hnode] at hok; exact hok.2
        | lam b => rw [hnode] at hok; obtain ⟨hb, hv⟩ := hok.2; exact ⟨hb, by rw [hget_old b hb]; exact hv⟩
        | app f a => rw [hnode] at hok; obtain ⟨hf, ha, hv⟩ := hok.2
                     exact ⟨hf, ha, by rw [hget_old f hf, hget_old a ha]; exact hv⟩
    inv_beta := fun l a r hm => by
      obtain ⟨hl, ha, hr, b, hlam, hsub⟩ := d.inv_beta l a r hm
      exact ⟨by omega, by omega, by omega, b, by rw [hget_old l hl]; exact hlam,
             by rw [hget_old r hr, hget_old a ha]; exact hsub⟩
    inv_subst := fun k a b r hm => by
      obtain ⟨ha, hb, hr, hsub⟩ := d.inv_subst k a b r hm
      exact ⟨by omega, by omega, by omega, by rw [hget_old r hr, hget_old a ha, hget_old b hb]; exact hsub⟩
  }
  ⟨id, d', by simp [d', hsz], by simp [d', hget_new],
    ⟨by simp [d', hsz]; omega, fun i hi => by simp [d', hget_old i hi]⟩⟩

def Dag.internVar (d : Dag) (k : Nat) : DagRes d (Term.var k) :=
  match d.rev[DNode.var k]? with
  | some id =>
    if hi : id < d.entries.size then
      if hn : d.entries[id].node = DNode.var k then
        ⟨id, d, hi, by have hok := (d.inv_node id hi).2; rw [hn] at hok; exact hok, .refl d⟩
      else d.pushEntry ⟨DNode.var k, k + 1, Term.var k⟩ ⟨rfl, rfl⟩
    else d.pushEntry ⟨DNode.var k, k + 1, Term.var k⟩ ⟨rfl, rfl⟩
  | none => d.pushEntry ⟨DNode.var k, k + 1, Term.var k⟩ ⟨rfl, rfl⟩
def Dag.internLam (d : Dag) (b : Nat) (hb : b < d.entries.size) :
    DagRes d (Term.lam d.entries[b].val) :=
  let fb (_ : Unit) := d.pushEntry ⟨DNode.lam b, d.entries[b].fdepth - 1, Term.lam d.entries[b].val⟩
      ⟨by simp only [freeDepth, (d.inv_node b hb).1], hb, rfl⟩
  match d.rev[DNode.lam b]? with
  | some id => if hi : id < d.entries.size then if hn : d.entries[id].node = DNode.lam b then
      ⟨id, d, hi, by have hok := (d.inv_node id hi).2; rw [hn] at hok; exact hok.2, .refl d⟩
      else fb () else fb ()
  | none => fb ()
def Dag.internApp (d : Dag) (f a : Nat) (hf : f < d.entries.size) (ha : a < d.entries.size) :
    DagRes d (Term.app d.entries[f].val d.entries[a].val) :=
  let fb (_ : Unit) := d.pushEntry ⟨DNode.app f a, Nat.max d.entries[f].fdepth d.entries[a].fdepth,
      Term.app d.entries[f].val d.entries[a].val⟩
      ⟨by simp only [freeDepth, (d.inv_node f hf).1, (d.inv_node a ha).1], hf, ha, rfl⟩
  match d.rev[DNode.app f a]? with
  | some id => if hi : id < d.entries.size then if hn : d.entries[id].node = DNode.app f a then
      ⟨id, d, hi, by have hok := (d.inv_node id hi).2; rw [hn] at hok; exact hok.2.2, .refl d⟩
      else fb () else fb ()
  | none => fb ()
def Dag.build (d : Dag) : (t : Term) → DagRes d t
  | Term.var k => d.internVar k
  | Term.lam b =>
    let r1 := d.build b; let r2 := r1.dag.internLam r1.id r1.lt
    ⟨r2.id, r2.dag, r2.lt, by rw [r2.val_eq, r1.val_eq], r1.ext.trans r2.ext⟩
  | Term.app f a =>
    let r1 := d.build f; let r2 := r1.dag.build a
    let r3 := r2.dag.internApp r1.id r2.id (Nat.lt_of_lt_of_le r1.lt r2.ext.le) r2.lt
    ⟨r3.id, r3.dag, r3.lt, by rw [r3.val_eq, r2.ext.get r1.id r1.lt, r1.val_eq, r2.val_eq],
      (r1.ext.trans r2.ext).trans r3.ext⟩

def Dag.cacheSubst (d : Dag) (k a b r : Nat)
    (ha : a < d.entries.size) (hb : b < d.entries.size) (hr : r < d.entries.size)
    (heq : d.entries[r].val = subst k d.entries[a].val d.entries[b].val) :
    { d' : Dag // DagExt d d' } :=
  ⟨{ d with
      substMemo := d.substMemo.insert (k, a, b) r
      inv_subst := fun k' a' b' r' hm => by
        rw [Std.HashMap.getElem?_insert] at hm; split at hm
        · rename_i hkey; have h1 : (k, a, b) = (k', a', b') := eq_of_beq hkey
          cases h1; cases Option.some.inj hm; exact ⟨ha, hb, hr, heq⟩
        · exact d.inv_subst k' a' b' r' hm },
   ⟨Nat.le_refl _, fun _ _ => rfl⟩⟩

def Dag.cacheBeta (d : Dag) (l a r : Nat)
    (hl : l < d.entries.size) (ha : a < d.entries.size) (hr : r < d.entries.size)
    (b : Term) (hlam : d.entries[l].val = Term.lam b)
    (heq : d.entries[r].val = subst 0 d.entries[a].val b) :
    { d' : Dag // DagExt d d' } :=
  ⟨{ d with
      betaMemo := d.betaMemo.insert (l, a) r
      inv_beta := fun l' a' r' hm => by
        rw [Std.HashMap.getElem?_insert] at hm; split at hm
        · rename_i hkey; have h1 : (l, a) = (l', a') := eq_of_beq hkey
          cases h1; cases Option.some.inj hm; exact ⟨hl, ha, hr, b, hlam, heq⟩
        · exact d.inv_beta l' a' r' hm },
   ⟨Nat.le_refl _, fun _ _ => rfl⟩⟩

/-- Safe general De Bruijn lift on the DAG (used only when `fdepth arg > 0`). -/
def Dag.liftNode (d : Dag) (cut : Nat) (b : Nat) (hb : b < d.entries.size) :
    DagRes d (lift cut d.entries[b].val) :=
  if hle : d.entries[b].fdepth ≤ cut then
    ⟨b, d, hb, by
      have hfd : freeDepth d.entries[b].val ≤ cut := by rw [← (d.inv_node b hb).1]; exact hle
      exact (lift_of_freeDepth_le hfd).symm, .refl d⟩
  else
    match hnode : d.entries[b].node with
    | DNode.var i =>
      have hval : d.entries[b].val = Term.var i := by
        have h := (d.inv_node b hb).2; rw [hnode] at h; exact h
      let r := d.internVar (if i < cut then i else i + 1)
      ⟨r.id, r.dag, r.lt, by rw [r.val_eq, hval]; rfl, r.ext⟩
    | DNode.lam bi =>
      have hok := (d.inv_node b hb).2
      have hbi : bi < b := by rw [hnode] at hok; exact hok.1
      have hval : d.entries[b].val = Term.lam d.entries[bi].val := by rw [hnode] at hok; exact hok.2
      let r1 := d.liftNode (cut + 1) bi (Nat.lt_trans hbi hb)
      let r2 := r1.dag.internLam r1.id r1.lt
      ⟨r2.id, r2.dag, r2.lt, by rw [r2.val_eq, r1.val_eq, hval]; rfl, r1.ext.trans r2.ext⟩
    | DNode.app fi ai =>
      have hok := (d.inv_node b hb).2
      have hfi : fi < b := by rw [hnode] at hok; exact hok.1
      have hai : ai < b := by rw [hnode] at hok; exact hok.2.1
      have hval : d.entries[b].val = Term.app d.entries[fi].val d.entries[ai].val := by
        rw [hnode] at hok; exact hok.2.2
      have hai_sz : ai < d.entries.size := Nat.lt_trans hai hb
      let r1 := d.liftNode cut fi (Nat.lt_trans hfi hb)
      let r2 := r1.dag.liftNode cut ai (Nat.lt_of_lt_of_le hai_sz r1.ext.le)
      let r3 := r2.dag.internApp r1.id r2.id (Nat.lt_of_lt_of_le r1.lt r2.ext.le) r2.lt
      ⟨r3.id, r3.dag, r3.lt, by
        rw [r3.val_eq, r2.ext.get r1.id r1.lt, r1.val_eq, r2.val_eq, r1.ext.get ai hai_sz, hval]; rfl,
        (r1.ext.trans r2.ext).trans r3.ext⟩
termination_by b

/-- Memoized DAG substitution with zero-lift closed-arg fast path (`fdepth arg = 0`)
and safe `liftNode` fallback for open arguments. -/
def Dag.substNode (d : Dag) (k a : Nat) (ha : a < d.entries.size)
    (b : Nat) (hb : b < d.entries.size) :
    DagRes d (subst k d.entries[a].val d.entries[b].val) :=
  if hle : d.entries[b].fdepth ≤ k then
    ⟨b, d, hb, by
      have hfd : freeDepth d.entries[b].val ≤ k := by rw [← (d.inv_node b hb).1]; exact hle
      exact (subst_of_freeDepth_le hfd).symm, .refl d⟩
  else
    match hm : d.substMemo[(k, a, b)]? with
    | some r =>
      have h := d.inv_subst k a b r hm
      if hr : r < d.entries.size then
        ⟨r, d, hr, by obtain ⟨_, _, _, hsub⟩ := h; exact hsub, .refl d⟩
      else False.elim (by obtain ⟨_, _, hr', _⟩ := h; exact hr hr')
    | none =>
      match hnode : d.entries[b].node with
      | DNode.var i =>
        have hval : d.entries[b].val = Term.var i := by
          have h := (d.inv_node b hb).2; rw [hnode] at h; exact h
        if hlt : i < k then ⟨b, d, hb, by rw [hval]; simp [subst, hlt], .refl d⟩
        else if heq : i = k then ⟨a, d, ha, by rw [hval, heq]; simp [subst], .refl d⟩
        else
          let r1 := d.internVar (i - 1)
          have ha1 := Nat.lt_of_lt_of_le ha r1.ext.le
          have hb1 := Nat.lt_of_lt_of_le hb r1.ext.le
          have hsub : (r1.dag.entries[r1.id]'(r1.lt)).val = subst k r1.dag.entries[a].val r1.dag.entries[b].val := by
            rw [r1.ext.get b hb, hval, r1.val_eq]; simp [subst, hlt, heq]
          let ⟨d2, he2⟩ := r1.dag.cacheSubst k a b r1.id ha1 hb1 r1.lt hsub
          ⟨r1.id, d2, Nat.lt_of_lt_of_le r1.lt he2.le, by
            rw [he2.get r1.id r1.lt, hsub, r1.ext.get a ha, r1.ext.get b hb], r1.ext.trans he2⟩
      | DNode.lam bi =>
        have hok := (d.inv_node b hb).2
        have hbi : bi < b := by rw [hnode] at hok; exact hok.1
        have hval : d.entries[b].val = Term.lam d.entries[bi].val := by rw [hnode] at hok; exact hok.2
        have hbi_sz : bi < d.entries.size := Nat.lt_trans hbi hb
        let ra : DagRes d (lift 0 d.entries[a].val) :=
          if hca : d.entries[a].fdepth = 0 then
            ⟨a, d, ha, (lift_of_freeDepth_le (by rw [← (d.inv_node a ha).1, hca]; exact Nat.zero_le 0)).symm, .refl d⟩
          else d.liftNode 0 a ha
        let r1 := ra.dag.substNode (k + 1) ra.id ra.lt bi (Nat.lt_of_lt_of_le hbi_sz ra.ext.le)
        let r2 := r1.dag.internLam r1.id r1.lt
        have he12 := (ra.ext.trans r1.ext).trans r2.ext
        have ha2 := Nat.lt_of_lt_of_le ha he12.le
        have hb2 := Nat.lt_of_lt_of_le hb he12.le
        have hsub : (r2.dag.entries[r2.id]'(r2.lt)).val = subst k r2.dag.entries[a].val r2.dag.entries[b].val := by
          rw [he12.get a ha, he12.get b hb, hval, subst, r2.val_eq, r1.val_eq, ra.val_eq, ra.ext.get bi hbi_sz]
        let ⟨d3, he3⟩ := r2.dag.cacheSubst k a b r2.id ha2 hb2 r2.lt hsub
        ⟨r2.id, d3, Nat.lt_of_lt_of_le r2.lt he3.le, by
          rw [he3.get r2.id r2.lt, hsub, he12.get a ha, he12.get b hb], he12.trans he3⟩
      | DNode.app fi ai =>
        have hok := (d.inv_node b hb).2
        have hfi : fi < b := by rw [hnode] at hok; exact hok.1
        have hai : ai < b := by rw [hnode] at hok; exact hok.2.1
        have hval : d.entries[b].val = Term.app d.entries[fi].val d.entries[ai].val := by
          rw [hnode] at hok; exact hok.2.2
        have hai_sz : ai < d.entries.size := Nat.lt_trans hai hb
        let r1 := d.substNode k a ha fi (Nat.lt_trans hfi hb)
        let r2 := r1.dag.substNode k a (Nat.lt_of_lt_of_le ha r1.ext.le) ai (Nat.lt_of_lt_of_le hai_sz r1.ext.le)
        let r3 := r2.dag.internApp r1.id r2.id (Nat.lt_of_lt_of_le r1.lt r2.ext.le) r2.lt
        have he123 := (r1.ext.trans r2.ext).trans r3.ext
        have ha3 := Nat.lt_of_lt_of_le ha he123.le
        have hb3 := Nat.lt_of_lt_of_le hb he123.le
        have hsub : (r3.dag.entries[r3.id]'(r3.lt)).val = subst k r3.dag.entries[a].val r3.dag.entries[b].val := by
          rw [he123.get a ha, he123.get b hb, hval, subst, r3.val_eq, r2.ext.get r1.id r1.lt,
              r1.val_eq, r2.val_eq, r1.ext.get a ha, r1.ext.get ai hai_sz]
        let ⟨d4, he4⟩ := r3.dag.cacheSubst k a b r3.id ha3 hb3 r3.lt hsub
        ⟨r3.id, d4, Nat.lt_of_lt_of_le r3.lt he4.le, by
          rw [he4.get r3.id r3.lt, hsub, he123.get a ha, he123.get b hb], he123.trans he4⟩
termination_by b

def ValidStack (d : Dag) (stk : List Nat) : Prop := ∀ x ∈ stk, x < d.entries.size
def DVal (d : Dag) (id : Nat) : Term := if h : id < d.entries.size then d.entries[id].val else var 0
def stackVals (d : Dag) (stk : List Nat) : List Term := stk.map (DVal d)
theorem DVal_ext {d1 d2 : Dag} (he : DagExt d1 d2) {id : Nat} (hi : id < d1.entries.size) :
    DVal d2 id = DVal d1 id := by simp only [DVal, hi, Nat.lt_of_lt_of_le hi he.le, dite_true, he.get id hi]
theorem stackVals_ext {d1 d2 : Dag} (he : DagExt d1 d2) {stk : List Nat} (hs : ValidStack d1 stk) :
    stackVals d2 stk = stackVals d1 stk := by
  induction stk with
  | nil => rfl
  | cons a rest ih =>
    have h1 := DVal_ext he (hs a (by simp))
    have h2 := ih (fun x hx => hs x (by simp [hx]))
    unfold stackVals at h2 ⊢; simp only [List.map_cons, h1, h2]
theorem ValidStack.ext {d1 d2 : Dag} (he : DagExt d1 d2) {stk : List Nat} (hs : ValidStack d1 stk) :
    ValidStack d2 stk := fun x hx => Nat.lt_of_lt_of_le (hs x hx) he.le
structure UnwindRes (d : Dag) (orig : Term) where
  cur : Nat
  stk : List Nat
  hcur : cur < d.entries.size
  hstk : ValidStack d stk
  eq : applyStack (DVal d cur) (stackVals d stk) = orig
def Dag.unwind (d : Dag) (c : Nat) (hc : c < d.entries.size)
    (stk : List Nat) (hstk : ValidStack d stk)
    (orig : Term) (heq : applyStack (DVal d c) (stackVals d stk) = orig) : UnwindRes d orig :=
  match hnode : d.entries[c].node with
  | DNode.app fi ai =>
    have hok := (d.inv_node c hc).2
    have hfi : fi < c := by rw [hnode] at hok; exact hok.1
    have hai : ai < c := by rw [hnode] at hok; exact hok.2.1
    have hval : d.entries[c].val = Term.app d.entries[fi].val d.entries[ai].val := by rw [hnode] at hok; exact hok.2.2
    have hfi_sz : fi < d.entries.size := Nat.lt_trans hfi hc
    have hai_sz : ai < d.entries.size := Nat.lt_trans hai hc
    have hstk' : ValidStack d (ai :: stk) := fun x hx => by
      simp only [List.mem_cons] at hx; rcases hx with rfl | hx'; exact hai_sz; exact hstk x hx'
    have heq' : applyStack (DVal d fi) (stackVals d (ai :: stk)) = orig := by
      rw [← heq]; simp only [stackVals, List.map_cons, applyStack, DVal, hc, hfi_sz, hai_sz, dite_true, hval]
    d.unwind fi hfi_sz (ai :: stk) hstk' orig heq'
  | _ => ⟨c, stk, hc, hstk, heq⟩
termination_by c
structure StepRes (d0 : Dag) (orig : Term) where
  dag : Dag
  cur : Nat
  stk : List Nat
  hcur : cur < dag.entries.size
  hstk : ValidStack dag stk
  ext : DagExt d0 dag
  head : Limb.Height.Head orig (applyStack (DVal dag cur) (stackVals dag stk))
def Dag.stepHead (d : Dag) (cur : Nat) (hcur : cur < d.entries.size)
    (stk : List Nat) (hstk : ValidStack d stk) :
    Option (StepRes d (applyStack (DVal d cur) (stackVals d stk))) :=
  let ⟨ucur, ustk, hucur, hustk, hueq⟩ := d.unwind cur hcur stk hstk _ rfl
  match ustk with
  | [] => none
  | arg :: stk' =>
    have harg : arg < d.entries.size := hustk arg (by simp)
    have hstk' : ValidStack d stk' := fun x hx => hustk x (by simp [hx])
    match hm : d.betaMemo[(ucur, arg)]? with
    | some r =>
      have hb := d.inv_beta ucur arg r hm
      if hr : r < d.entries.size then
        some ⟨d, r, stk', hr, hstk', .refl d, by
          obtain ⟨_, _, _, body, hlam, hsub⟩ := hb
          rw [← hueq]; simp only [stackVals, List.map_cons, applyStack]
          have h1 : DVal d ucur = Term.lam body := by simp [DVal, hucur, hlam]
          have h2 : DVal d r = subst 0 (DVal d arg) body := by simp [DVal, hr, harg, hsub]
          rw [h1, h2]; exact head_applyStack .root _⟩
      else none
    | none =>
      match hnode : d.entries[ucur].node with
      | DNode.lam bi =>
        have hok := (d.inv_node ucur hucur).2
        have hbi : bi < ucur := by rw [hnode] at hok; exact hok.1
        have hbi_sz : bi < d.entries.size := Nat.lt_trans hbi hucur
        have hval : d.entries[ucur].val = Term.lam d.entries[bi].val := by rw [hnode] at hok; exact hok.2
        let res := d.substNode 0 arg harg bi hbi_sz
        let ⟨d2, he2⟩ := res.dag.cacheBeta ucur arg res.id
          (Nat.lt_of_lt_of_le hucur res.ext.le) (Nat.lt_of_lt_of_le harg res.ext.le) res.lt
          d.entries[bi].val (by rw [res.ext.get ucur hucur]; exact hval)
          (by rw [res.val_eq, res.ext.get arg harg])
        have he := res.ext.trans he2
        have hr2 : res.id < d2.entries.size := Nat.lt_of_lt_of_le res.lt he2.le
        some ⟨d2, res.id, stk', hr2, hstk'.ext he, he, by
          rw [← hueq, stackVals_ext he hstk']; simp only [stackVals, List.map_cons, applyStack]
          have h1 : DVal d ucur = Term.lam d.entries[bi].val := by simp [DVal, hucur, hval]
          have h2 : DVal d2 res.id = subst 0 (DVal d arg) d.entries[bi].val := by
            simp only [DVal, hr2, harg, dite_true, he2.get res.id res.lt, res.val_eq]
          rw [h1, h2]; exact head_applyStack .root _⟩
      | _ => none
structure RunRes (d0 : Dag) (orig : Term) where
  dag : Dag
  cur : Nat
  stk : List Nat
  hcur : cur < dag.entries.size
  hstk : ValidStack dag stk
  ext : DagExt d0 dag
  steps : Steps orig (applyStack (DVal dag cur) (stackVals dag stk))

def runHeadSteps (n : Nat) (d0 d : Dag) (he : DagExt d0 d) (cur : Nat) (hcur : cur < d.entries.size)
    (stk : List Nat) (hstk : ValidStack d stk) (orig : Term)
    (acc : Steps orig (applyStack (DVal d cur) (stackVals d stk))) : Option (RunRes d0 orig) :=
  match n with
  | 0 =>
    let ⟨ucur, ustk, hucur, hustk, hueq⟩ := d.unwind cur hcur stk hstk _ rfl
    some ⟨d, ucur, ustk, hucur, hustk, he, hueq.symm ▸ acc⟩
  | k + 1 =>
    match d.stepHead cur hcur stk hstk with
    | none => none
    | some sr =>
      runHeadSteps k d0 sr.dag (he.trans sr.ext) sr.cur sr.hcur sr.stk sr.hstk orig
        (acc.trans (.next sr.head.beta .refl))

/-- Proof-carrying isolated-stack pump certifier on a parsed `Term`. -/
def certifyIsoPump (t : Term) (start period growth : Nat) : Option (PLift (¬ HasNormalForm t)) :=
  match period with
  | 0 => none
  | p + 1 =>
    let r0 := Dag.empty.build t
    have h0 : Steps t (applyStack (DVal r0.dag r0.id) (stackVals r0.dag [])) := by
      have eq0 : applyStack (DVal r0.dag r0.id) (stackVals r0.dag []) = t := by
        simp [applyStack, stackVals, DVal, r0.lt, r0.val_eq]
      rw [eq0]; exact .refl
    match runHeadSteps start r0.dag r0.dag (.refl _) r0.id r0.lt [] (fun _ h => by simp at h) t h0 with
    | none => none
    | some r1 =>
      match hstk1 : r1.stk with
      | [] => none
      | a1 :: _ =>
        have ha1 : a1 < r1.dag.entries.size := r1.hstk a1 (by rw [hstk1]; simp)
        have hiso : ValidStack r1.dag [a1] := fun x hx => by
          simp only [List.mem_singleton] at hx; subst hx; exact ha1
        match r1.dag.stepHead r1.cur r1.hcur [a1] hiso with
        | none => none
        | some s1 =>
          match runHeadSteps p s1.dag s1.dag (.refl _) s1.cur s1.hcur s1.stk s1.hstk _ .refl with
          | none => none
          | some r2 =>
            match hstk2 : r2.stk with
            | [] => none
            | a2 :: rest2 =>
              if hcur_eq : r2.cur = r1.cur then
                if ha_eq : a2 = a1 then
                  if rest2.length == growth then
                    have hsel : Limb.Routes.spine
                        (app (DVal r1.dag r1.cur) (DVal r1.dag a1))
                        (applyStack (DVal r1.dag r1.cur) (stackVals r1.dag r1.stk)) = true := by
                      rw [hstk1]; exact spine_applyStack _ _
                    have he12 := s1.ext.trans r2.ext
                    have hret : Limb.Routes.spine
                        (app (DVal r1.dag r1.cur) (DVal r1.dag a1))
                        (applyStack (DVal r2.dag r2.cur) (stackVals r2.dag r2.stk)) = true := by
                      rw [hstk2, hcur_eq, ha_eq]
                      simp only [stackVals, List.map_cons, applyStack]
                      rw [DVal_ext he12 r1.hcur, DVal_ext he12 ha1]
                      exact spine_applyStack _ _
                    have hhead : Limb.Height.Head
                        (app (DVal r1.dag r1.cur) (DVal r1.dag a1))
                        (applyStack (DVal s1.dag s1.cur) (stackVals s1.dag s1.stk)) := s1.head
                    some ⟨Limb.Trap.backwards r1.steps (Limb.Routes.grows hsel hhead r2.steps hret)⟩
                  else none
                else none
              else none

/-- Decidable Term-level isolated-stack pump verifier. -/
def verifyIsoPump (t : Term) (start period growth : Nat) : Bool := (certifyIsoPump t start period growth).isSome
theorem verifyIsoPump_sound {t start period growth} (h : verifyIsoPump t start period growth = true) :
    ¬ HasNormalForm t := by
  unfold verifyIsoPump at h; cases hc : certifyIsoPump t start period growth with
  | none => simp [hc] at h | some pf => exact pf.down
/-- Decidable BLC-level isolated-stack pump verifier (`BIP <bits> <start> <period> <growth>`). -/
def verifyBlcIsoPump (bits : String) (start period growth : Nat) : Bool :=
  match parseBlc bits with | none => false | some t => verifyIsoPump t start period growth
theorem verifyBlcIsoPump_sound {bits start period growth}
    (h : verifyBlcIsoPump bits start period growth = true) :
    ∃ t, parseBlc bits = some t ∧ ¬ HasNormalForm t := by
  unfold verifyBlcIsoPump at h; cases hp : parseBlc bits with
  | none => simp [hp] at h | some t => rw [hp] at h; exact ⟨t, rfl, verifyIsoPump_sound h⟩

-- Positive check: BLC 44 Row 5 (LID 239162577: 115,156 WHNF steps, period 35,698, growth 2,087)
#guard verifyBlcIsoPump "01000101101010000110011000000001111100110110" 79458 35698 2087 == true
-- Negative checks: normalizers (`I`, `c2 c2`) and wrong growth
#guard verifyBlcIsoPump "0010" 0 1 0 == false
#guard verifyBlcIsoPump "0100000111001110100000011100111010" 0 1 0 == false
#guard verifyBlcIsoPump "01000101101010000110011000000001111100110110" 79458 35698 2088 == false

end Limb.Theory.IsolatedPump
