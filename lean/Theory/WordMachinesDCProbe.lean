import Std.Data.HashMap
import Theory.WordMachinesDCBase

/-!
Eta-free memoized CBN demand prober (`probeLoop` on `H1` DAG with `Std.HashMap` cache)
for Mode `DC` (DemandCycle, Note 49).
Zero `sorry`, zero `axiom`, zero `partial`, standard Lean axioms only.
-/
namespace Limb.Theory.WordMachines
open Limb.Trap Limb.Trap.Term Limb.Height Limb.Verify

namespace DC

inductive DNode where
  | X
  | Q
  | F
  | H (a : Nat)
  | H1 (a b : Nat)
  | K (a : Nat)
  | App (a b : Nat)
  deriving DecidableEq, Hashable

def DNode.lt (n : Nat) : DNode → Prop
  | .X | .Q | .F => True
  | .H a | .K a => a < n
  | .H1 a b | .App a b => a < n ∧ b < n

def DagWf (nodes : Array DNode) : Prop :=
  ∀ (i : Nat) (h : i < nodes.size), (nodes[i]).lt i

def Extends (a b : Array DNode) : Prop :=
  a.size ≤ b.size ∧ ∀ (i : Nat), i < a.size → b[i]? = a[i]?

theorem Extends.refl (a : Array DNode) : Extends a a := ⟨Nat.le_refl _, fun _ _ => rfl⟩

theorem Extends.trans {a b c : Array DNode} (h1 : Extends a b) (h2 : Extends b c) : Extends a c :=
  ⟨Nat.le_trans h1.1 h2.1, fun i hi => (h2.2 i (Nat.lt_of_lt_of_le hi h1.1)).trans (h1.2 i hi)⟩

def evalNode (L : Laws) (q x : Term) (nodes : Array DNode) : Nat → Nat → Term
  | 0, _ => x
  | fuel + 1, i =>
    match nodes[i]? with
    | none | some .X => x
    | some .Q => q
    | some .F => L.f
    | some (.H a) => H L (evalNode L q x nodes fuel a)
    | some (.H1 a b) => app (H L (evalNode L q x nodes fuel a)) (evalNode L q x nodes fuel b)
    | some (.K a) => KTerm (evalNode L q x nodes fuel a)
    | some (.App a b) => app (evalNode L q x nodes fuel a) (evalNode L q x nodes fuel b)

def denoteNode (L : Laws) (q x : Term) (nodes : Array DNode) (i : Nat) : Term :=
  evalNode L q x nodes (i + 1) i

theorem evalNode_ge (L : Laws) (q x : Term) (nodes : Array DNode) (hwf : DagWf nodes) :
    ∀ (i : Nat), i < nodes.size → ∀ (fuel : Nat), i < fuel →
      evalNode L q x nodes fuel i = denoteNode L q x nodes i := by
  intro i
  induction i using Nat.strongRecOn with
  | ind i ih =>
    intro hi fuel hlt
    cases fuel with
    | zero => omega
    | succ f =>
      have hget : nodes[i]? = some nodes[i] := Array.getElem?_eq_getElem hi
      have hnd := hwf i hi
      simp only [denoteNode, evalNode, hget]
      cases hval : nodes[i] with
      | X | Q | F => rfl
      | H a =>
        rw [hval] at hnd; simp only [DNode.lt] at hnd; dsimp only
        rw [ih a hnd (Nat.lt_trans hnd hi) f (by omega),
            ih a hnd (Nat.lt_trans hnd hi) i hnd]
      | K a =>
        rw [hval] at hnd; simp only [DNode.lt] at hnd; dsimp only
        rw [ih a hnd (Nat.lt_trans hnd hi) f (by omega),
            ih a hnd (Nat.lt_trans hnd hi) i hnd]
      | H1 a b =>
        rw [hval] at hnd; simp only [DNode.lt] at hnd; dsimp only
        rw [ih a hnd.1 (Nat.lt_trans hnd.1 hi) f (by omega),
            ih a hnd.1 (Nat.lt_trans hnd.1 hi) i hnd.1,
            ih b hnd.2 (Nat.lt_trans hnd.2 hi) f (by omega),
            ih b hnd.2 (Nat.lt_trans hnd.2 hi) i hnd.2]
      | App a b =>
        rw [hval] at hnd; simp only [DNode.lt] at hnd; dsimp only
        rw [ih a hnd.1 (Nat.lt_trans hnd.1 hi) f (by omega),
            ih a hnd.1 (Nat.lt_trans hnd.1 hi) i hnd.1,
            ih b hnd.2 (Nat.lt_trans hnd.2 hi) f (by omega),
            ih b hnd.2 (Nat.lt_trans hnd.2 hi) i hnd.2]

theorem evalNode_ext (L : Laws) (q x : Term) {n1 n2 : Array DNode}
    (hwf : DagWf n1) (hext : Extends n1 n2) :
    ∀ (f j : Nat), j < n1.size → evalNode L q x n2 f j = evalNode L q x n1 f j := by
  intro f
  induction f with
  | zero => intro _ _; rfl
  | succ f ihf =>
    intro j hj
    have hnj := hwf j hj
    have hget1 : n1[j]? = some n1[j] := Array.getElem?_eq_getElem hj
    have hget2 : n2[j]? = some n1[j] := (hext.2 j hj).trans hget1
    simp only [evalNode, hget1, hget2]
    cases hjv : n1[j] with
    | X | Q | F => rfl
    | H c => rw [hjv] at hnj; simp only [DNode.lt] at hnj; dsimp only; rw [ihf c (Nat.lt_trans hnj hj)]
    | K c => rw [hjv] at hnj; simp only [DNode.lt] at hnj; dsimp only; rw [ihf c (Nat.lt_trans hnj hj)]
    | H1 c d =>
      rw [hjv] at hnj; simp only [DNode.lt] at hnj; dsimp only
      rw [ihf c (Nat.lt_trans hnj.1 hj), ihf d (Nat.lt_trans hnj.2 hj)]
    | App c d =>
      rw [hjv] at hnj; simp only [DNode.lt] at hnj; dsimp only
      rw [ihf c (Nat.lt_trans hnj.1 hj), ihf d (Nat.lt_trans hnj.2 hj)]

theorem denoteNode_ext (L : Laws) (q x : Term) {n1 n2 : Array DNode}
    (hwf : DagWf n1) (hext : Extends n1 n2) (i : Nat) (hi : i < n1.size) :
    denoteNode L q x n2 i = denoteNode L q x n1 i :=
  evalNode_ext L q x hwf hext (i + 1) i hi

theorem denoteNode_unfold (L : Laws) (q x : Term) (nodes : Array DNode) (hwf : DagWf nodes)
    (i : Nat) (hi : i < nodes.size) :
    denoteNode L q x nodes i =
      match nodes[i] with
      | .X => x | .Q => q | .F => L.f
      | .H a => H L (denoteNode L q x nodes a)
      | .H1 a b => app (H L (denoteNode L q x nodes a)) (denoteNode L q x nodes b)
      | .K a => KTerm (denoteNode L q x nodes a)
      | .App a b => app (denoteNode L q x nodes a) (denoteNode L q x nodes b) := by
  have hnd := hwf i hi
  change evalNode L q x nodes (i + 1) i = _
  simp only [evalNode, Array.getElem?_eq_getElem hi]
  cases hval : nodes[i] with
  | X | Q | F => rfl
  | H a => rw [hval] at hnd; simp only [DNode.lt] at hnd; dsimp only; rw [evalNode_ge L q x nodes hwf a (Nat.lt_trans hnd hi) i hnd]
  | K a => rw [hval] at hnd; simp only [DNode.lt] at hnd; dsimp only; rw [evalNode_ge L q x nodes hwf a (Nat.lt_trans hnd hi) i hnd]
  | H1 a b =>
    rw [hval] at hnd; simp only [DNode.lt] at hnd; dsimp only
    rw [evalNode_ge L q x nodes hwf a (Nat.lt_trans hnd.1 hi) i hnd.1,
        evalNode_ge L q x nodes hwf b (Nat.lt_trans hnd.2 hi) i hnd.2]
  | App a b =>
    rw [hval] at hnd; simp only [DNode.lt] at hnd; dsimp only
    rw [evalNode_ge L q x nodes hwf a (Nat.lt_trans hnd.1 hi) i hnd.1,
        evalNode_ge L q x nodes hwf b (Nat.lt_trans hnd.2 hi) i hnd.2]

structure PEnv where
  nodes : Array DNode
  intern : Std.HashMap DNode Nat
  done : Std.HashMap Nat Nat

def PEnv.empty : PEnv := ⟨#[], {}, {}⟩

def PEnvWf (L : Laws) (q x : Term) (env : PEnv) : Prop :=
  DagWf env.nodes ∧
  ∀ u v, env.done[u]? = some v →
    u < env.nodes.size ∧ v < env.nodes.size ∧
    Steps (denoteNode L q x env.nodes u) (denoteNode L q x env.nodes v)

theorem penv_empty_wf (L : Laws) (q x : Term) : PEnvWf L q x PEnv.empty :=
  ⟨fun _ hi => by simp [PEnv.empty] at hi, fun _ _ hg => by simp [PEnv.empty] at hg⟩

def mkNode (env : PEnv) (nd : DNode) : PEnv × Nat :=
  match env.intern[nd]? with
  | some idx =>
    if h : idx < env.nodes.size then
      if env.nodes[idx] == nd then (env, idx)
      else
        let id := env.nodes.size
        (⟨env.nodes.push nd, env.intern.insert nd id, env.done⟩, id)
    else
      let id := env.nodes.size
      (⟨env.nodes.push nd, env.intern.insert nd id, env.done⟩, id)
  | none =>
    let id := env.nodes.size
    (⟨env.nodes.push nd, env.intern.insert nd id, env.done⟩, id)

theorem mkNode_spec (L : Laws) (q x : Term) (env : PEnv) (nd : DNode)
    (hwf : PEnvWf L q x env) (hnd : nd.lt env.nodes.size) :
    let r := mkNode env nd
    PEnvWf L q x r.1 ∧ Extends env.nodes r.1.nodes ∧
    ∃ hi : r.2 < r.1.nodes.size, r.1.nodes[r.2] = nd := by
  have hpush :
      let e' : PEnv := ⟨env.nodes.push nd, env.intern.insert nd env.nodes.size, env.done⟩
      PEnvWf L q x e' ∧ Extends env.nodes e'.nodes ∧
      ∃ hi : env.nodes.size < e'.nodes.size, e'.nodes[env.nodes.size] = nd := by
    have hext : Extends env.nodes (env.nodes.push nd) := by
      refine ⟨by simp, fun i hi => ?_⟩
      rw [Array.getElem?_push_lt hi, Array.getElem?_eq_getElem hi]
    have hdag : DagWf (env.nodes.push nd) := by
      intro i hi
      rw [Array.size_push] at hi
      by_cases hlt : i < env.nodes.size
      · rw [Array.getElem_push_lt hlt]; exact hwf.1 i hlt
      · have heq : i = env.nodes.size := by omega
        subst heq; rw [Array.getElem_push_eq]; exact hnd
    have hdone : ∀ u v, env.done[u]? = some v →
        u < (env.nodes.push nd).size ∧ v < (env.nodes.push nd).size ∧
        Steps (denoteNode L q x (env.nodes.push nd) u) (denoteNode L q x (env.nodes.push nd) v) := by
      intro u v hget
      obtain ⟨hu, hv, hs⟩ := hwf.2 u v hget
      refine ⟨Nat.lt_of_lt_of_le hu hext.1, Nat.lt_of_lt_of_le hv hext.1, ?_⟩
      rw [denoteNode_ext L q x hwf.1 hext u hu, denoteNode_ext L q x hwf.1 hext v hv]
      exact hs
    refine ⟨⟨hdag, hdone⟩, hext, by simp [Array.size_push], by simp [Array.getElem_push_eq]⟩
  unfold mkNode
  cases env.intern[nd]? with
  | none => exact hpush
  | some idx =>
    dsimp only
    split
    · rename_i hlt
      split
      · rename_i hbeq
        exact ⟨hwf, Extends.refl _, hlt, eq_of_beq hbeq⟩
      · exact hpush
    · exact hpush

theorem mkNode_X (L : Laws) (q x : Term) (env : PEnv) (hwf : PEnvWf L q x env) :
    let r := mkNode env .X
    PEnvWf L q x r.1 ∧ Extends env.nodes r.1.nodes ∧ r.2 < r.1.nodes.size ∧
    denoteNode L q x r.1.nodes r.2 = x := by
  obtain ⟨hwf', hext, hi, hget⟩ := mkNode_spec L q x env .X hwf trivial
  refine ⟨hwf', hext, hi, ?_⟩
  rw [denoteNode_unfold L q x _ hwf'.1 _ hi, hget]

theorem mkNode_Q (L : Laws) (q x : Term) (env : PEnv) (hwf : PEnvWf L q x env) :
    let r := mkNode env .Q
    PEnvWf L q x r.1 ∧ Extends env.nodes r.1.nodes ∧ r.2 < r.1.nodes.size ∧
    denoteNode L q x r.1.nodes r.2 = q := by
  obtain ⟨hwf', hext, hi, hget⟩ := mkNode_spec L q x env .Q hwf trivial
  refine ⟨hwf', hext, hi, ?_⟩
  rw [denoteNode_unfold L q x _ hwf'.1 _ hi, hget]

theorem mkNode_F (L : Laws) (q x : Term) (env : PEnv) (hwf : PEnvWf L q x env) :
    let r := mkNode env .F
    PEnvWf L q x r.1 ∧ Extends env.nodes r.1.nodes ∧ r.2 < r.1.nodes.size ∧
    denoteNode L q x r.1.nodes r.2 = L.f := by
  obtain ⟨hwf', hext, hi, hget⟩ := mkNode_spec L q x env .F hwf trivial
  refine ⟨hwf', hext, hi, ?_⟩
  rw [denoteNode_unfold L q x _ hwf'.1 _ hi, hget]

theorem mkNode_H (L : Laws) (q x : Term) (env : PEnv) (a : Nat)
    (hwf : PEnvWf L q x env) (ha : a < env.nodes.size) :
    let r := mkNode env (.H a)
    PEnvWf L q x r.1 ∧ Extends env.nodes r.1.nodes ∧ r.2 < r.1.nodes.size ∧
    denoteNode L q x r.1.nodes r.2 = H L (denoteNode L q x env.nodes a) := by
  obtain ⟨hwf', hext, hi, hget⟩ := mkNode_spec L q x env (.H a) hwf ha
  refine ⟨hwf', hext, hi, ?_⟩
  rw [denoteNode_unfold L q x _ hwf'.1 _ hi, hget]; dsimp only
  rw [denoteNode_ext L q x hwf.1 hext a ha]

theorem mkNode_K (L : Laws) (q x : Term) (env : PEnv) (a : Nat)
    (hwf : PEnvWf L q x env) (ha : a < env.nodes.size) :
    let r := mkNode env (.K a)
    PEnvWf L q x r.1 ∧ Extends env.nodes r.1.nodes ∧ r.2 < r.1.nodes.size ∧
    denoteNode L q x r.1.nodes r.2 = KTerm (denoteNode L q x env.nodes a) := by
  obtain ⟨hwf', hext, hi, hget⟩ := mkNode_spec L q x env (.K a) hwf ha
  refine ⟨hwf', hext, hi, ?_⟩
  rw [denoteNode_unfold L q x _ hwf'.1 _ hi, hget]; dsimp only
  rw [denoteNode_ext L q x hwf.1 hext a ha]

theorem mkNode_H1 (L : Laws) (q x : Term) (env : PEnv) (a b : Nat)
    (hwf : PEnvWf L q x env) (ha : a < env.nodes.size) (hb : b < env.nodes.size) :
    let r := mkNode env (.H1 a b)
    PEnvWf L q x r.1 ∧ Extends env.nodes r.1.nodes ∧ r.2 < r.1.nodes.size ∧
    denoteNode L q x r.1.nodes r.2 = app (H L (denoteNode L q x env.nodes a)) (denoteNode L q x env.nodes b) := by
  obtain ⟨hwf', hext, hi, hget⟩ := mkNode_spec L q x env (.H1 a b) hwf ⟨ha, hb⟩
  refine ⟨hwf', hext, hi, ?_⟩
  rw [denoteNode_unfold L q x _ hwf'.1 _ hi, hget]; dsimp only
  rw [denoteNode_ext L q x hwf.1 hext a ha, denoteNode_ext L q x hwf.1 hext b hb]

theorem mkNode_App (L : Laws) (q x : Term) (env : PEnv) (a b : Nat)
    (hwf : PEnvWf L q x env) (ha : a < env.nodes.size) (hb : b < env.nodes.size) :
    let r := mkNode env (.App a b)
    PEnvWf L q x r.1 ∧ Extends env.nodes r.1.nodes ∧ r.2 < r.1.nodes.size ∧
    denoteNode L q x r.1.nodes r.2 = app (denoteNode L q x env.nodes a) (denoteNode L q x env.nodes b) := by
  obtain ⟨hwf', hext, hi, hget⟩ := mkNode_spec L q x env (.App a b) hwf ⟨ha, hb⟩
  refine ⟨hwf', hext, hi, ?_⟩
  rw [denoteNode_unfold L q x _ hwf'.1 _ hi, hget]; dsimp only
  rw [denoteNode_ext L q x hwf.1 hext a ha, denoteNode_ext L q x hwf.1 hext b hb]

def recordDone (env : PEnv) (u v : Nat) : PEnv :=
  ⟨env.nodes, env.intern, env.done.insert u v⟩

theorem recordDone_wf (L : Laws) (q x : Term) (env : PEnv) (u v : Nat)
    (hwf : PEnvWf L q x env) (hu : u < env.nodes.size) (hv : v < env.nodes.size)
    (hs : Steps (denoteNode L q x env.nodes u) (denoteNode L q x env.nodes v)) :
    PEnvWf L q x (recordDone env u v) := by
  refine ⟨hwf.1, fun a b hget => ?_⟩
  simp only [recordDone, Std.HashMap.getElem?_insert] at hget
  split at hget
  · rename_i heq
    have hua : u = a := by simpa using heq
    subst hua; cases hget; exact ⟨hu, hv, hs⟩
  · exact hwf.2 a b hget

mutual
  def readActBase (env : PEnv) : DAct → Option (PEnv × Nat)
    | .F => some (mkNode env .F)
    | .Q => some (mkNode env .Q)
    | .H w => match readVal env w with | none => none | some (env, u) => some (mkNode env (.H u))
    | .K w => match readVal env w with | none => none | some (env, u) => some (mkNode env (.K u))
    | .B _ => none

  def readValAux (env : PEnv) (acc : Nat) : List DAct → Option (PEnv × Nat)
    | [] => some (env, acc)
    | .B y :: rest =>
      match readVal env y with
      | none => none
      | some (env, yn) =>
        let p := mkNode env (.H1 acc yn)
        readValAux p.1 p.2 rest
    | _ :: _ => none

  def readVal (env : PEnv) : List DAct → Option (PEnv × Nat)
    | [] => none
    | a :: rest =>
      match readActBase env a with
      | none => none
      | some (env, base) => readValAux env base rest
end

def readApplyA (env : PEnv) (c : DAct) (arg : Nat) : Option (PEnv × Nat) :=
  match c with
  | .F => let p := mkNode env .F; some (mkNode p.1 (.App p.2 arg))
  | .Q => let p := mkNode env .Q; some (mkNode p.1 (.App p.2 arg))
  | .H w =>
    match readVal env w with
    | none => none
    | some (env, u) => let p := mkNode env (.H u); some (mkNode p.1 (.App p.2 arg))
  | .K w =>
    match readVal env w with
    | none => none
    | some (env, u) => let p := mkNode env (.K u); some (mkNode p.1 (.App p.2 arg))
  | .B y =>
    match readVal env y with
    | none => none
    | some (env, yn) =>
      let p1 := mkNode env (.K yn)
      let p2 := mkNode p1.1 (.App arg p1.2)
      some (mkNode p2.1 (.App arg p2.2))

def readCtx (env : PEnv) : List DAct → Nat → Option (PEnv × Nat)
  | [], arg => some (env, arg)
  | c :: rest, arg =>
    match readCtx env rest arg with
    | none => none
    | some (env, inner) => readApplyA env c inner

theorem pair_eq_elim {α β : Type} {p : α × β} {a : α} {b : β} (h : p = (a, b)) :
    p.1 = a ∧ p.2 = b := by rw [h]; exact ⟨rfl, rfl⟩

mutual
  theorem readActBase_spec (L : Laws) (q x : Term) : ∀ (env : PEnv) (a : DAct) (env' : PEnv) (id : Nat),
      PEnvWf L q x env → readActBase env a = some (env', id) →
      PEnvWf L q x env' ∧ Extends env.nodes env'.nodes ∧ id < env'.nodes.size ∧
      denoteNode L q x env'.nodes id = denoteA L q a
    | env, .F, env', id, hwf, h => by
      simp only [readActBase, Option.some.injEq] at h
      obtain ⟨h1, h2⟩ := pair_eq_elim h; subst h1; subst h2
      exact mkNode_F L q x env hwf
    | env, .Q, env', id, hwf, h => by
      simp only [readActBase, Option.some.injEq] at h
      obtain ⟨h1, h2⟩ := pair_eq_elim h; subst h1; subst h2
      exact mkNode_Q L q x env hwf
    | env, .H w, env', id, hwf, h => by
      simp only [readActBase] at h
      cases h1 : readVal env w with
      | none => rw [h1] at h; cases h
      | some p =>
        rw [h1] at h; simp only [Option.some.injEq] at h
        obtain ⟨he, hi'⟩ := pair_eq_elim h; subst he; subst hi'
        obtain ⟨hwf1, hext1, hu, hdu⟩ := readVal_spec L q x env w p.1 p.2 hwf h1
        obtain ⟨hwf2, hext2, hi, hd2⟩ := mkNode_H L q x p.1 p.2 hwf1 hu
        exact ⟨hwf2, hext1.trans hext2, hi, by rw [hd2, hdu]; rfl⟩
    | env, .K w, env', id, hwf, h => by
      simp only [readActBase] at h
      cases h1 : readVal env w with
      | none => rw [h1] at h; cases h
      | some p =>
        rw [h1] at h; simp only [Option.some.injEq] at h
        obtain ⟨he, hi'⟩ := pair_eq_elim h; subst he; subst hi'
        obtain ⟨hwf1, hext1, hu, hdu⟩ := readVal_spec L q x env w p.1 p.2 hwf h1
        obtain ⟨hwf2, hext2, hi, hd2⟩ := mkNode_K L q x p.1 p.2 hwf1 hu
        exact ⟨hwf2, hext1.trans hext2, hi, by rw [hd2, hdu]; rfl⟩
    | _, .B _, _, _, _, h => by cases h

  theorem readValAux_spec (L : Laws) (q x : Term) : ∀ (env : PEnv) (acc : Nat) (bs : List DAct)
      (env' : PEnv) (id : Nat),
      PEnvWf L q x env → acc < env.nodes.size → readValAux env acc bs = some (env', id) →
      PEnvWf L q x env' ∧ Extends env.nodes env'.nodes ∧ id < env'.nodes.size ∧
      denoteNode L q x env'.nodes id = denoteValAux L q (denoteNode L q x env.nodes acc) bs
    | env, acc, [], env', id, hwf, hacc, h => by
      simp only [readValAux, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h; exact ⟨hwf, Extends.refl _, hacc, rfl⟩
    | env, acc, .B y :: rest, env', id, hwf, hacc, h => by
      simp only [readValAux] at h
      cases h1 : readVal env y with
      | none => rw [h1] at h; cases h
      | some p =>
        rw [h1] at h; dsimp only at h
        obtain ⟨hwf1, hext1, hy, hdy⟩ := readVal_spec L q x env y p.1 p.2 hwf h1
        have hacc1 : acc < p.1.nodes.size := Nat.lt_of_lt_of_le hacc hext1.1
        obtain ⟨hwf2, hext2, hi, hd2⟩ := mkNode_H1 L q x p.1 acc p.2 hwf1 hacc1 hy
        obtain ⟨hwf3, hext3, hid, hd3⟩ :=
          readValAux_spec L q x (mkNode p.1 (.H1 acc p.2)).1 (mkNode p.1 (.H1 acc p.2)).2
            rest env' id hwf2 hi h
        refine ⟨hwf3, (hext1.trans hext2).trans hext3, hid, ?_⟩
        rw [hd3, hd2, denoteNode_ext L q x hwf.1 hext1 acc hacc, hdy]; rfl
    | _, _, .F :: _, _, _, _, _, h | _, _, .Q :: _, _, _, _, _, h
    | _, _, .H _ :: _, _, _, _, _, h | _, _, .K _ :: _, _, _, _, _, h => by cases h

  theorem readVal_spec (L : Laws) (q x : Term) : ∀ (env : PEnv) (w : List DAct) (env' : PEnv) (id : Nat),
      PEnvWf L q x env → readVal env w = some (env', id) →
      PEnvWf L q x env' ∧ Extends env.nodes env'.nodes ∧ id < env'.nodes.size ∧
      denoteNode L q x env'.nodes id = denoteVal L q w
    | _, [], _, _, _, h => by cases h
    | env, a :: rest, env', id, hwf, h => by
      simp only [readVal] at h
      cases h1 : readActBase env a with
      | none => rw [h1] at h; cases h
      | some p =>
        rw [h1] at h
        obtain ⟨hwf1, hext1, hb, hdb⟩ := readActBase_spec L q x env a p.1 p.2 hwf h1
        obtain ⟨hwf2, hext2, hid, hd2⟩ := readValAux_spec L q x p.1 p.2 rest env' id hwf1 hb h
        exact ⟨hwf2, hext1.trans hext2, hid, by rw [hd2, hdb]; rfl⟩
end

theorem readApplyA_spec (L : Laws) (q x : Term) (env : PEnv) (c : DAct) (arg : Nat)
    (env' : PEnv) (id : Nat) (hwf : PEnvWf L q x env) (harg : arg < env.nodes.size)
    (h : readApplyA env c arg = some (env', id)) :
    PEnvWf L q x env' ∧ Extends env.nodes env'.nodes ∧ id < env'.nodes.size ∧
    denoteNode L q x env'.nodes id = applyA L q c (denoteNode L q x env.nodes arg) := by
  cases c with
  | F =>
    simp only [readApplyA, Option.some.injEq] at h
    obtain ⟨he, hi'⟩ := pair_eq_elim h; subst he; subst hi'
    obtain ⟨hwf1, hext1, hf, hdf⟩ := mkNode_F L q x env hwf
    have ha1 := Nat.lt_of_lt_of_le harg hext1.1
    obtain ⟨hwf2, hext2, hi, hdi⟩ := mkNode_App L q x _ (mkNode env .F).2 arg hwf1 hf ha1
    exact ⟨hwf2, hext1.trans hext2, hi, by rw [hdi, hdf, denoteNode_ext L q x hwf.1 hext1 arg harg]; rfl⟩
  | Q =>
    simp only [readApplyA, Option.some.injEq] at h
    obtain ⟨he, hi'⟩ := pair_eq_elim h; subst he; subst hi'
    obtain ⟨hwf1, hext1, hq, hdq⟩ := mkNode_Q L q x env hwf
    have ha1 := Nat.lt_of_lt_of_le harg hext1.1
    obtain ⟨hwf2, hext2, hi, hdi⟩ := mkNode_App L q x _ (mkNode env .Q).2 arg hwf1 hq ha1
    exact ⟨hwf2, hext1.trans hext2, hi, by rw [hdi, hdq, denoteNode_ext L q x hwf.1 hext1 arg harg]; rfl⟩
  | H w =>
    simp only [readApplyA] at h
    cases h1 : readVal env w with
    | none => rw [h1] at h; cases h
    | some p =>
      rw [h1] at h; simp only [Option.some.injEq] at h
      obtain ⟨he, hi'⟩ := pair_eq_elim h; subst he; subst hi'
      obtain ⟨hwf1, hext1, hu, hdu⟩ := readVal_spec L q x env w p.1 p.2 hwf h1
      obtain ⟨hwf2, hext2, hh, hdh⟩ := mkNode_H L q x p.1 p.2 hwf1 hu
      have ha2 := Nat.lt_of_lt_of_le harg (hext1.trans hext2).1
      obtain ⟨hwf3, hext3, hi, hdi⟩ := mkNode_App L q x _ (mkNode p.1 (.H p.2)).2 arg hwf2 hh ha2
      exact ⟨hwf3, (hext1.trans hext2).trans hext3, hi, by
        rw [hdi, hdh, hdu, denoteNode_ext L q x hwf.1 (hext1.trans hext2) arg harg]; rfl⟩
  | K w =>
    simp only [readApplyA] at h
    cases h1 : readVal env w with
    | none => rw [h1] at h; cases h
    | some p =>
      rw [h1] at h; simp only [Option.some.injEq] at h
      obtain ⟨he, hi'⟩ := pair_eq_elim h; subst he; subst hi'
      obtain ⟨hwf1, hext1, hu, hdu⟩ := readVal_spec L q x env w p.1 p.2 hwf h1
      obtain ⟨hwf2, hext2, hk, hdk⟩ := mkNode_K L q x p.1 p.2 hwf1 hu
      have ha2 := Nat.lt_of_lt_of_le harg (hext1.trans hext2).1
      obtain ⟨hwf3, hext3, hi, hdi⟩ := mkNode_App L q x _ (mkNode p.1 (.K p.2)).2 arg hwf2 hk ha2
      exact ⟨hwf3, (hext1.trans hext2).trans hext3, hi, by
        rw [hdi, hdk, hdu, denoteNode_ext L q x hwf.1 (hext1.trans hext2) arg harg]; rfl⟩
  | B y =>
    simp only [readApplyA] at h
    cases h1 : readVal env y with
    | none => rw [h1] at h; cases h
    | some p =>
      rw [h1] at h; simp only [Option.some.injEq] at h
      obtain ⟨he, hi'⟩ := pair_eq_elim h; subst he; subst hi'
      obtain ⟨hwf1, hext1, hy, hdy⟩ := readVal_spec L q x env y p.1 p.2 hwf h1
      obtain ⟨hwf2, hext2, hky, hdky⟩ := mkNode_K L q x p.1 p.2 hwf1 hy
      have ha2 := Nat.lt_of_lt_of_le harg (hext1.trans hext2).1
      obtain ⟨hwf3, hext3, ha1, hda1⟩ := mkNode_App L q x _ arg (mkNode p.1 (.K p.2)).2 hwf2 ha2 hky
      have ha3 := Nat.lt_of_lt_of_le harg ((hext1.trans hext2).trans hext3).1
      obtain ⟨hwf4, hext4, hi, hdi⟩ := mkNode_App L q x _ arg _ hwf3 ha3 ha1
      exact ⟨hwf4, ((hext1.trans hext2).trans hext3).trans hext4, hi, by
        rw [hdi, hda1, hdky, hdy,
            denoteNode_ext L q x hwf.1 ((hext1.trans hext2).trans hext3) arg harg,
            denoteNode_ext L q x hwf.1 (hext1.trans hext2) arg harg]; rfl⟩

theorem readCtx_spec (L : Laws) (q x : Term) : ∀ (env : PEnv) (w : List DAct) (arg : Nat)
    (env' : PEnv) (id : Nat),
    PEnvWf L q x env → arg < env.nodes.size → readCtx env w arg = some (env', id) →
    PEnvWf L q x env' ∧ Extends env.nodes env'.nodes ∧ id < env'.nodes.size ∧
    denoteNode L q x env'.nodes id = applyW L q w (denoteNode L q x env.nodes arg)
  | env, [], arg, env', id, hwf, harg, h => by
    simp only [readCtx, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h; exact ⟨hwf, Extends.refl _, harg, rfl⟩
  | env, c :: rest, arg, env', id, hwf, harg, h => by
    simp only [readCtx] at h
    cases h1 : readCtx env rest arg with
    | none => rw [h1] at h; cases h
    | some p =>
      rw [h1] at h
      obtain ⟨hwf1, hext1, hin, hdin⟩ := readCtx_spec L q x env rest arg p.1 p.2 hwf harg h1
      obtain ⟨hwf2, hext2, hid, hd2⟩ := readApplyA_spec L q x p.1 c p.2 env' id hwf1 hin h
      exact ⟨hwf2, hext1.trans hext2, hid, by rw [hd2, hdin]; rfl⟩

inductive PFrame where
  | arg (source y : Nat)
  | done (source : Nat)

def probeLoop : Nat → PEnv → Nat → List PFrame → Bool
  | 0, _, _, _ => false
  | fuel + 1, env, t, stk =>
    match env.nodes[t]? with
    | none => false
    | some .X => true
    | some .Q => false
    | some (.App a b) =>
      match env.done[t]? with
      | some res => probeLoop fuel env res stk
      | none => probeLoop fuel env a (.arg t b :: stk)
    | some nd =>
      match stk with
      | [] => false
      | .done src :: stk' => probeLoop fuel (recordDone env src t) t stk'
      | .arg src y :: stk' =>
        match nd with
        | .F =>
          let p1 := mkNode env (.H y)
          let p2 := mkNode p1.1 (.App y p1.2)
          probeLoop fuel p2.1 p2.2 (.done src :: stk')
        | .H a =>
          let p1 := mkNode env (.H1 a y)
          probeLoop fuel p1.1 p1.2 (.done src :: stk')
        | .H1 a b =>
          let p1 := mkNode env (.K b)
          let p2 := mkNode p1.1 (.App y p1.2)
          let p3 := mkNode p2.1 (.App y p2.2)
          let p4 := mkNode p3.1 (.App a p3.2)
          probeLoop fuel p4.1 p4.2 (.done src :: stk')
        | .K a => probeLoop fuel env a (.done src :: stk')
        | _ => false

def PStackWf (L : Laws) (q x : Term) (nodes : Array DNode) (root : Term) : List PFrame → Nat → Prop
  | [], t => t < nodes.size ∧ HeadForce root (denoteNode L q x nodes t)
  | .arg src y :: stk, t =>
    src < nodes.size ∧ y < nodes.size ∧ t < nodes.size ∧
    Steps (denoteNode L q x nodes src) (app (denoteNode L q x nodes t) (denoteNode L q x nodes y)) ∧
    PStackWf L q x nodes root stk src
  | .done src :: stk, t =>
    src < nodes.size ∧ t < nodes.size ∧
    Steps (denoteNode L q x nodes src) (denoteNode L q x nodes t) ∧
    PStackWf L q x nodes root stk src

theorem pstack_force (L : Laws) (q x : Term) (nodes : Array DNode) (root : Term) :
    ∀ (stk : List PFrame) (t : Nat),
      PStackWf L q x nodes root stk t → HeadForce root (denoteNode L q x nodes t)
  | [], _, h => h.2
  | .arg src _ :: stk, _, ⟨_, _, _, hs, hr⟩ =>
    (pstack_force L q x nodes root stk src hr).trans ((HeadForce.of_steps hs).trans (HeadForce.appL _ _))
  | .done src :: stk, _, ⟨_, _, hs, hr⟩ =>
    (pstack_force L q x nodes root stk src hr).trans (HeadForce.of_steps hs)

theorem pstack_ext (L : Laws) (q x : Term) {n1 n2 : Array DNode} (root : Term)
    (hwf : DagWf n1) (hext : Extends n1 n2) :
    ∀ (stk : List PFrame) (t : Nat),
      PStackWf L q x n1 root stk t → PStackWf L q x n2 root stk t
  | [], t, ⟨ht, hf⟩ =>
    ⟨Nat.lt_of_lt_of_le ht hext.1, by rw [denoteNode_ext L q x hwf hext t ht]; exact hf⟩
  | .arg src y :: stk, t, ⟨hs, hy, ht, hst, hr⟩ =>
    ⟨Nat.lt_of_lt_of_le hs hext.1, Nat.lt_of_lt_of_le hy hext.1, Nat.lt_of_lt_of_le ht hext.1,
     by rw [denoteNode_ext L q x hwf hext src hs, denoteNode_ext L q x hwf hext t ht,
            denoteNode_ext L q x hwf hext y hy]; exact hst,
     pstack_ext L q x root hwf hext stk src hr⟩
  | .done src :: stk, t, ⟨hs, ht, hst, hr⟩ =>
    ⟨Nat.lt_of_lt_of_le hs hext.1, Nat.lt_of_lt_of_le ht hext.1,
     by rw [denoteNode_ext L q x hwf hext src hs, denoteNode_ext L q x hwf hext t ht]; exact hst,
     pstack_ext L q x root hwf hext stk src hr⟩

theorem pstack_step (L : Laws) (q x : Term) (nodes : Array DNode) (root : Term)
    (stk : List PFrame) {u v : Nat} (hv : v < nodes.size)
    (hst : Steps (denoteNode L q x nodes u) (denoteNode L q x nodes v))
    (hstk : PStackWf L q x nodes root stk u) : PStackWf L q x nodes root stk v := by
  cases stk with
  | nil => exact ⟨hv, hstk.2.trans (HeadForce.of_steps hst)⟩
  | cons f stk' =>
    cases f with
    | arg src y => exact ⟨hstk.1, hstk.2.1, hv, hstk.2.2.2.1.trans (hst.context (fun z => app z _) Beta.left), hstk.2.2.2.2⟩
    | done src => exact ⟨hstk.1, hv, hstk.2.2.1.trans hst, hstk.2.2.2⟩

theorem probeLoop_sound (L : Laws) (q x : Term) (root : Term) :
    ∀ (fuel : Nat) (env : PEnv) (t : Nat) (stk : List PFrame),
      PEnvWf L q x env → PStackWf L q x env.nodes root stk t →
      probeLoop fuel env t stk = true → HeadForce root x
  | 0, _, _, _, _, _, h => by cases h
  | fuel + 1, env, t, stk, hwf, hstk, h => by
    have ht : t < env.nodes.size := by
      cases stk with
      | nil => exact hstk.1
      | cons f _ => cases f with | arg _ _ => exact hstk.2.2.1 | done _ => exact hstk.2.1
    have hget : env.nodes[t]? = some env.nodes[t] := Array.getElem?_eq_getElem ht
    simp only [probeLoop, hget] at h
    have hnd := hwf.1 t ht
    cases hval : env.nodes[t] with
    | X =>
      have hf := pstack_force L q x env.nodes root stk t hstk
      rw [denoteNode_unfold L q x _ hwf.1 t ht, hval] at hf; exact hf
    | Q => rw [hval] at h; cases h
    | App a b =>
      rw [hval] at h hnd; simp only [DNode.lt] at hnd
      cases hd : env.done[t]? with
      | some res =>
        rw [hd] at h
        obtain ⟨_, hres, hst⟩ := hwf.2 t res hd
        exact probeLoop_sound L q x root fuel env res stk hwf (pstack_step L q x env.nodes root stk hres hst hstk) h
      | none =>
        rw [hd] at h
        have ha : a < env.nodes.size := Nat.lt_trans hnd.1 ht
        have hb : b < env.nodes.size := Nat.lt_trans hnd.2 ht
        have hst : Steps (denoteNode L q x env.nodes t)
            (app (denoteNode L q x env.nodes a) (denoteNode L q x env.nodes b)) := by
          rw [denoteNode_unfold L q x _ hwf.1 t ht, hval]; exact .refl
        exact probeLoop_sound L q x root fuel env a (.arg t b :: stk) hwf ⟨ht, hb, ha, hst, hstk⟩ h
    | F =>
      rw [hval] at h
      cases stk with
      | nil => cases h
      | cons f stk' =>
        cases f with
        | done src =>
          obtain ⟨hsrc, _, hst, hr⟩ := hstk
          exact probeLoop_sound L q x root fuel (recordDone env src t) t stk'
            (recordDone_wf L q x env src t hwf hsrc ht hst)
            (pstack_step L q x env.nodes root stk' ht hst hr) h
        | arg src y =>
          obtain ⟨hsrc, hy, _, hst, hr⟩ := hstk; dsimp only at h
          let p1 := mkNode env (.H y)
          let p2 := mkNode p1.1 (.App y p1.2)
          obtain ⟨hwf1, hext1, hhy, hdhy⟩ := mkNode_H L q x env y hwf hy
          have hy1 := Nat.lt_of_lt_of_le hy hext1.1
          obtain ⟨hwf2, hext2, ht', hdt'⟩ := mkNode_App L q x p1.1 y p1.2 hwf1 hy1 hhy
          have hext := hext1.trans hext2
          have hstep : Steps (denoteNode L q x p2.1.nodes src) (denoteNode L q x p2.1.nodes p2.2) := by
            rw [denoteNode_ext L q x hwf.1 hext src hsrc, hdt', denoteNode_ext L q x hwf.1 hext1 y hy, hdhy]
            rw [denoteNode_unfold L q x _ hwf.1 t ht, hval] at hst
            exact hst.trans (L.lawF _).steps
          exact probeLoop_sound L q x root fuel p2.1 p2.2 (.done src :: stk') hwf2
            ⟨Nat.lt_of_lt_of_le hsrc hext.1, ht', hstep, pstack_ext L q x root hwf.1 hext stk' src hr⟩ h
    | H a =>
      rw [hval] at h hnd; simp only [DNode.lt] at hnd
      cases stk with
      | nil => cases h
      | cons f stk' =>
        cases f with
        | done src =>
          obtain ⟨hsrc, _, hst, hr⟩ := hstk
          exact probeLoop_sound L q x root fuel (recordDone env src t) t stk'
            (recordDone_wf L q x env src t hwf hsrc ht hst)
            (pstack_step L q x env.nodes root stk' ht hst hr) h
        | arg src y =>
          obtain ⟨hsrc, hy, _, hst, hr⟩ := hstk; dsimp only at h
          have ha : a < env.nodes.size := Nat.lt_trans hnd ht
          let p1 := mkNode env (.H1 a y)
          obtain ⟨hwf1, hext1, ht', hdt'⟩ := mkNode_H1 L q x env a y hwf ha hy
          have hstep : Steps (denoteNode L q x p1.1.nodes src) (denoteNode L q x p1.1.nodes p1.2) := by
            rw [denoteNode_ext L q x hwf.1 hext1 src hsrc, hdt']
            rw [denoteNode_unfold L q x _ hwf.1 t ht, hval] at hst; exact hst
          exact probeLoop_sound L q x root fuel p1.1 p1.2 (.done src :: stk') hwf1
            ⟨Nat.lt_of_lt_of_le hsrc hext1.1, ht', hstep, pstack_ext L q x root hwf.1 hext1 stk' src hr⟩ h
    | H1 a b =>
      rw [hval] at h hnd; simp only [DNode.lt] at hnd
      cases stk with
      | nil => cases h
      | cons f stk' =>
        cases f with
        | done src =>
          obtain ⟨hsrc, _, hst, hr⟩ := hstk
          exact probeLoop_sound L q x root fuel (recordDone env src t) t stk'
            (recordDone_wf L q x env src t hwf hsrc ht hst)
            (pstack_step L q x env.nodes root stk' ht hst hr) h
        | arg src y =>
          obtain ⟨hsrc, hy, _, hst, hr⟩ := hstk; dsimp only at h
          have ha : a < env.nodes.size := Nat.lt_trans hnd.1 ht
          have hb : b < env.nodes.size := Nat.lt_trans hnd.2 ht
          have hm1 := mkNode_K L q x env b hwf hb
          cases hp1 : mkNode env (.K b) with | mk e1 kb =>
          rw [hp1] at hm1 h; dsimp only at hm1 h
          obtain ⟨hwf1, hext1, hkb, hdkb⟩ := hm1
          have hy1 := Nat.lt_of_lt_of_le hy hext1.1
          have hm2 := mkNode_App L q x e1 y kb hwf1 hy1 hkb
          cases hp2 : mkNode e1 (.App y kb) with | mk e2 yk =>
          rw [hp2] at hm2 h; dsimp only at hm2 h
          obtain ⟨hwf2, hext2, hyk, hdyk⟩ := hm2
          have hy2 := Nat.lt_of_lt_of_le hy (hext1.trans hext2).1
          have hm3 := mkNode_App L q x e2 y yk hwf2 hy2 hyk
          cases hp3 : mkNode e2 (.App y yk) with | mk e3 yyk =>
          rw [hp3] at hm3 h; dsimp only at hm3 h
          obtain ⟨hwf3, hext3, hyyk, hdyyk⟩ := hm3
          have ha3 := Nat.lt_of_lt_of_le ha ((hext1.trans hext2).trans hext3).1
          have hm4 := mkNode_App L q x e3 a yyk hwf3 ha3 hyyk
          cases hp4 : mkNode e3 (.App a yyk) with | mk e4 t' =>
          rw [hp4] at hm4 h; dsimp only at hm4 h
          obtain ⟨hwf4, hext4, ht', hdt'⟩ := hm4
          have hext := ((hext1.trans hext2).trans hext3).trans hext4
          have hstep : Steps (denoteNode L q x e4.nodes src) (denoteNode L q x e4.nodes t') := by
            rw [denoteNode_ext L q x hwf.1 hext src hsrc, hdt', hdyyk, hdyk, hdkb,
                denoteNode_ext L q x hwf.1 ((hext1.trans hext2).trans hext3) a ha,
                denoteNode_ext L q x hwf.1 (hext1.trans hext2) y hy,
                denoteNode_ext L q x hwf.1 hext1 y hy]
            rw [denoteNode_unfold L q x _ hwf.1 t ht, hval] at hst
            exact hst.trans (L.lawH _ _ _).steps
          exact probeLoop_sound L q x root fuel e4 t' (.done src :: stk') hwf4
            ⟨Nat.lt_of_lt_of_le hsrc hext.1, ht', hstep, pstack_ext L q x root hwf.1 hext stk' src hr⟩ h
    | K a =>
      rw [hval] at h hnd; simp only [DNode.lt] at hnd
      cases stk with
      | nil => cases h
      | cons f stk' =>
        cases f with
        | done src =>
          obtain ⟨hsrc, _, hst, hr⟩ := hstk
          exact probeLoop_sound L q x root fuel (recordDone env src t) t stk'
            (recordDone_wf L q x env src t hwf hsrc ht hst)
            (pstack_step L q x env.nodes root stk' ht hst hr) h
        | arg src y =>
          obtain ⟨hsrc, _, _, hst, hr⟩ := hstk
          have ha : a < env.nodes.size := Nat.lt_trans hnd ht
          have hstep : Steps (denoteNode L q x env.nodes src) (denoteNode L q x env.nodes a) := by
            rw [denoteNode_unfold L q x _ hwf.1 t ht, hval] at hst
            exact hst.trans (KTerm_step _ _).steps
          exact probeLoop_sound L q x root fuel env a (.done src :: stk') hwf ⟨hsrc, ha, hstep, hr⟩ h

def runProbe (w : List DAct) (fuel : Nat) : Bool :=
  let p0 := mkNode PEnv.empty .X
  match readCtx p0.1 w p0.2 with
  | none => false
  | some (env, rootId) => probeLoop fuel env rootId []

theorem runProbe_sound (L : Laws) (q x : Term) (w : List DAct) (fuel : Nat)
    (h : runProbe w fuel = true) : HeadForce (applyW L q w x) x := by
  unfold runProbe at h; dsimp only at h
  obtain ⟨hwf1, _, hx, hdx⟩ := mkNode_X L q x PEnv.empty (penv_empty_wf L q x)
  cases hr : readCtx (mkNode PEnv.empty .X).1 w (mkNode PEnv.empty .X).2 with
  | none => rw [hr] at h; cases h
  | some p =>
    rw [hr] at h
    obtain ⟨hwf2, _, hid, hd⟩ := readCtx_spec L q x _ w _ p.1 p.2 hwf1 hx hr
    rw [hdx] at hd
    exact probeLoop_sound L q x (applyW L q w x) fuel p.1 p.2 [] hwf2
      ⟨hid, hd ▸ HeadForce.refl _⟩ h

def runProbeStrict (w : List DAct) (fuel : Nat) : Bool :=
  match w with
  | .F :: rest =>
    let p0 := mkNode PEnv.empty .X
    match readCtx p0.1 rest p0.2 with
    | none => false
    | some (env, rId) =>
      let p1 := mkNode env (.H rId)
      let p2 := mkNode p1.1 (.App rId p1.2)
      probeLoop fuel p2.1 p2.2 []
  | _ => false

theorem runProbeStrict_sound (L : Laws) (q x : Term) (w : List DAct) (fuel : Nat)
    (h : runProbeStrict w fuel = true) : HeadStrict (applyW L q w x) x := by
  cases w with
  | nil => cases h
  | cons c rest =>
    cases c with
    | F =>
      simp only [runProbeStrict] at h
      obtain ⟨hwf1, _, hx, hdx⟩ := mkNode_X L q x PEnv.empty (penv_empty_wf L q x)
      cases hr : readCtx (mkNode PEnv.empty .X).1 rest (mkNode PEnv.empty .X).2 with
      | none => rw [hr] at h; cases h
      | some p =>
        rw [hr] at h; dsimp only at h
        obtain ⟨hwf2, _, hrid, hdr⟩ := readCtx_spec L q x _ rest _ p.1 p.2 hwf1 hx hr
        rw [hdx] at hdr
        obtain ⟨hwf3, hext3, hhr, hdhr⟩ := mkNode_H L q x p.1 p.2 hwf2 hrid
        have hrid3 := Nat.lt_of_lt_of_le hrid hext3.1
        obtain ⟨hwf4, _, hst, hdst⟩ := mkNode_App L q x _ p.2 (mkNode p.1 (.H p.2)).2 hwf3 hrid3 hhr
        rw [denoteNode_ext L q x hwf2.1 hext3 p.2 hrid, hdhr, hdr] at hdst
        have hf := probeLoop_sound L q x (app (applyW L q rest x) (H L (applyW L q rest x)))
          fuel _ _ [] hwf4 ⟨hst, hdst ▸ HeadForce.refl _⟩ h
        exact (L.lawF (applyW L q rest x)).headStrict.trans_force hf
    | _ => cases h

end DC

end Limb.Theory.WordMachines
