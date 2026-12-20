import Std.Data.HashSet
import Trap
import Confluence
import Theory.DecoratedChurch
/-!
Pure-beta (zero eta) sharing-aware DAG normalizer (`BDagNorm` / `BDN`).
Certifies `HasNormalForm t` in `O(|DAG| + |steps|)` time without unfolding
exponentially-sized normal forms. Zero Mathlib, zero `sorry`, zero `partial`.
-/
namespace Limb.Theory.DagNorm
open Limb.Trap Limb.Trap.Term Limb.Theory.DecoratedChurch
def liftIter (cut : Nat) : Nat → Term → Term
  | 0, t => t | d + 1, t => lift cut (liftIter cut d t)
def isLam : Term → Bool | lam _ => true | _ => false
theorem liftIter_var (cut d i : Nat) : liftIter cut d (var i) = var (if i < cut then i else i + d) := by
  induction d with
  | zero => simp [liftIter]
  | succ d ih =>
    simp only [liftIter, ih, lift]; by_cases h : i < cut
    · simp [h]
    · have h2 : ¬ (i + d < cut) := by omega
      simp [h, h2]; omega
theorem liftIter_lam (cut d : Nat) (b : Term) : liftIter cut d (lam b) = lam (liftIter (cut + 1) d b) := by
  induction d with | zero => rfl | succ _ ih => simp [liftIter, ih, lift]
theorem liftIter_app (cut d : Nat) (f a : Term) : liftIter cut d (app f a) = app (liftIter cut d f) (liftIter cut d a) := by
  induction d with | zero => rfl | succ _ ih => simp [liftIter, ih, lift]
theorem isLam_liftIter (cut d : Nat) (t : Term) : isLam (liftIter cut d t) = isLam t := by
  induction d with | zero => rfl | succ _ ih => rw [liftIter]; cases h : liftIter cut _ t <;> simp_all [lift, isLam]
theorem beta_lift_inv {cut : Nat} {t w : Term} (hb : Beta (lift cut t) w) : ∃ u, Beta t u := by
  induction t generalizing cut w with
  | var _ => simp only [lift] at hb; split at hb <;> cases hb
  | lam b ih => simp only [lift] at hb; cases hb with | body hb' => obtain ⟨u, hu⟩ := ih hb'; exact ⟨lam u, .body hu⟩
  | app f a ihf iha =>
    simp only [lift] at hb; cases f with
    | lam bf => exact ⟨subst 0 a bf, .root⟩
    | var i => cases hb with
      | left hb' => obtain ⟨f', hf'⟩ := ihf hb'; exact ⟨app f' a, .left hf'⟩
      | right hb' => obtain ⟨a', ha'⟩ := iha hb'; exact ⟨app (var i) a', .right ha'⟩
    | app f1 f2 => cases hb with
      | left hb' => obtain ⟨f', hf'⟩ := ihf hb'; exact ⟨app f' a, .left hf'⟩
      | right hb' => obtain ⟨a', ha'⟩ := iha hb'; exact ⟨app (app f1 f2) a', .right ha'⟩
theorem normal_liftIter {cut d : Nat} {t : Term} (hn : Normal t) : Normal (liftIter cut d t) := by
  induction d with | zero => exact hn | succ _ ih => exact fun ⟨_, hb⟩ => ih (beta_lift_inv hb)
theorem beta_subst_neutral_inv {k : Nat} {a b w : Term} (hla : isLam a = false)
    (hb : Beta (subst k a b) w) : (∃ u, Beta a u) ∨ (∃ u, Beta b u) := by
  induction b generalizing k a w with
  | var i =>
    simp only [subst] at hb; split at hb
    · cases hb
    · split at hb
      · exact .inl ⟨w, hb⟩
      · cases hb
  | lam body ih =>
    simp only [subst] at hb; cases hb with | body hb' =>
      rcases ih (by cases a <;> simp_all [lift, isLam]) hb' with ⟨u, hu⟩ | ⟨u, hu⟩
      · exact .inl (beta_lift_inv hu)
      · exact .inr ⟨lam u, .body hu⟩
  | app f u ihf ihu =>
    simp only [subst] at hb; cases f with
    | lam bf => exact .inr ⟨subst 0 u bf, .root⟩
    | app f1 f2 => cases hb with
      | left hb' => rcases ihf hla hb' with h | ⟨f', hf'⟩; exact .inl h; exact .inr ⟨app f' u, .left hf'⟩
      | right hb' => rcases ihu hla hb' with h | ⟨u', hu'⟩; exact .inl h; exact .inr ⟨app (app f1 f2) u', .right hu'⟩
    | var i =>
      simp only [subst] at hb; split at hb
      · cases hb with | left hb' => cases hb' | right hb' => rcases ihu hla hb' with h | ⟨u', hu'⟩; exact .inl h; exact .inr ⟨app (var i) u', .right hu'⟩
      · split at hb
        · cases a with
          | lam _ => cases hla
          | var _ => cases hb with | left hb' => cases hb' | right hb' => rcases ihu hla hb' with h | ⟨u', hu'⟩; exact .inl h; exact .inr ⟨app (var i) u', .right hu'⟩
          | app _ _ => cases hb with | left hb' => exact .inl ⟨_, hb'⟩ | right hb' => rcases ihu hla hb' with h | ⟨u', hu'⟩; exact .inl h; exact .inr ⟨app (var i) u', .right hu'⟩
        · cases hb with | left hb' => cases hb' | right hb' => rcases ihu hla hb' with h | ⟨u', hu'⟩; exact .inl h; exact .inr ⟨app (var i) u', .right hu'⟩
theorem isLam_subst_false {k : Nat} {a b : Term} (hla : isLam a = false) (hlb : isLam b = false) : isLam (subst k a b) = false := by
  cases b with | lam _ => cases hlb | app _ _ => rfl | var _ => simp only [subst]; split; rfl; split; exact hla; rfl
theorem steps_liftIter {cut d : Nat} {t u : Term} (h : Steps t u) : Steps (liftIter cut d t) (liftIter cut d u) := by
  induction d with | zero => exact h | succ _ ih => exact steps_lift_of ih
theorem steps_subst {k : Nat} {a a' b b' : Term} (ha : Steps a a') (hb : Steps b b') : Steps (subst k a b) (subst k a' b') := by
  have h1 : ∀ {x y}, Steps x y → Steps (subst k x b) (subst k y b) := by
    intro x y h; induction h with | refl => exact .refl | next s _ ih => exact ((Par.refl b).sub s.par k).steps.trans ih
  have h2 : ∀ {x y}, Steps x y → Steps (subst k a' x) (subst k a' y) := by
    intro x y h; induction h with | refl => exact .refl | next s _ ih => exact (s.par.sub (Par.refl a') k).steps.trans ih
  exact (h1 ha).trans (h2 hb)
inductive DNode where
  | var (i : Nat) | lam (b : Nat) | app (f a : Nat) | liftN (cut d x : Nat) | sub (k a b : Nat)
  deriving DecidableEq, Repr
def DNode.wf (idx : Nat) : DNode → Bool
  | .var _ => true | .lam b => b < idx | .app f a => f < idx && a < idx | .liftN _ _ x => x < idx | .sub _ a b => a < idx && b < idx
def dagWf (nodes : Array DNode) : Bool :=
  (List.range nodes.size).all fun i => match nodes[i]? with | some nd => nd.wf i | none => true
def semAux (nodes : Array DNode) : Nat → Nat → Term
  | 0, _ => var 0
  | fuel + 1, id => match nodes[id]? with
    | some (.var i) => var i | some (.lam b) => lam (semAux nodes fuel b)
    | some (.app f a) => app (semAux nodes fuel f) (semAux nodes fuel a)
    | some (.liftN c d x) => liftIter c d (semAux nodes fuel x)
    | some (.sub k a b) => subst k (semAux nodes fuel a) (semAux nodes fuel b) | none => var 0
def sem (nodes : Array DNode) (id : Nat) : Term := semAux nodes (id + 1) id
theorem lt_size_of_some {α : Type} {a : Array α} {i : Nat} {v : α} (h : a[i]? = some v) : i < a.size :=
  Nat.lt_of_not_le fun hge => by simp [Array.getElem?_eq_none hge] at h
theorem dagWf_at {nodes : Array DNode} (hwf : dagWf nodes = true) {i : Nat} {nd : DNode} (h : nodes[i]? = some nd) : nd.wf i = true := by
  have hlt := lt_size_of_some h; simp only [dagWf, List.all_eq_true, List.mem_range] at hwf; have := hwf i hlt; rwa [h] at this
theorem semAux_eq {nodes : Array DNode} (hwf : dagWf nodes = true) : ∀ n id fuel, id ≤ n → id < fuel → semAux nodes fuel id = sem nodes id := by
  intro n; induction n with
  | zero =>
    intro id fuel hle hlt; have hid : id = 0 := by omega
    subst hid; cases fuel with | zero => omega | succ f =>
    simp only [sem, semAux]; cases hnd : nodes[0]? with | none => rfl | some nd => have hw := dagWf_at hwf hnd; cases nd <;> simp [DNode.wf] at hw ⊢
  | succ n ih =>
    intro id fuel hle hlt; cases fuel with | zero => omega | succ f =>
    simp only [sem, semAux]; cases hnd : nodes[id]? with | none => rfl | some nd =>
    have hw := dagWf_at hwf hnd; cases nd with
    | var _ => rfl
    | lam b => dsimp only; simp only [DNode.wf, decide_eq_true_eq] at hw; rw [ih b f (by omega) (by omega), ih b id (by omega) hw]
    | app u v => dsimp only; simp only [DNode.wf, Bool.and_eq_true, decide_eq_true_eq] at hw
                 rw [ih u f (by omega) (by omega), ih v f (by omega) (by omega), ih u id (by omega) hw.1, ih v id (by omega) hw.2]
    | liftN c d x => dsimp only; simp only [DNode.wf, decide_eq_true_eq] at hw; rw [ih x f (by omega) (by omega), ih x id (by omega) hw]
    | sub k a b => dsimp only; simp only [DNode.wf, Bool.and_eq_true, decide_eq_true_eq] at hw
                   rw [ih a f (by omega) (by omega), ih b f (by omega) (by omega), ih a id (by omega) hw.1, ih b id (by omega) hw.2]
theorem sem_var {nodes : Array DNode} {i id : Nat} (h : nodes[id]? = some (.var i)) : sem nodes id = var i := by simp [sem, semAux, h]
theorem sem_lam {nodes : Array DNode} (hwf : dagWf nodes = true) {b id : Nat} (h : nodes[id]? = some (.lam b)) : sem nodes id = lam (sem nodes b) := by
  have hw := dagWf_at hwf h; simp only [DNode.wf, decide_eq_true_eq] at hw; simp only [sem, semAux, h]; exact congrArg lam (semAux_eq hwf id b id (by omega) hw)
theorem sem_app {nodes : Array DNode} (hwf : dagWf nodes = true) {f a id : Nat} (h : nodes[id]? = some (.app f a)) : sem nodes id = app (sem nodes f) (sem nodes a) := by
  have hw := dagWf_at hwf h; simp only [DNode.wf, Bool.and_eq_true, decide_eq_true_eq] at hw; simp only [sem, semAux, h]; exact app_eq (semAux_eq hwf id f id (by omega) hw.1) (semAux_eq hwf id a id (by omega) hw.2)
theorem sem_liftN {nodes : Array DNode} (hwf : dagWf nodes = true) {c d x id : Nat} (h : nodes[id]? = some (.liftN c d x)) : sem nodes id = liftIter c d (sem nodes x) := by
  have hw := dagWf_at hwf h; simp only [DNode.wf, decide_eq_true_eq] at hw; simp only [sem, semAux, h]; exact congrArg (liftIter c d) (semAux_eq hwf id x id (by omega) hw)
theorem sem_sub {nodes : Array DNode} (hwf : dagWf nodes = true) {k a b id : Nat} (h : nodes[id]? = some (.sub k a b)) : sem nodes id = subst k (sem nodes a) (sem nodes b) := by
  have hw := dagWf_at hwf h; simp only [DNode.wf, Bool.and_eq_true, decide_eq_true_eq] at hw; simp only [sem, semAux, h]
  exact congr (congrArg (subst k) (semAux_eq hwf id a id (by omega) hw.1)) (semAux_eq hwf id b id (by omega) hw.2)
def checkMatch (nodes : Array DNode) (id : Nat) : Term → Bool
  | var i => nodes[id]? == some (.var i)
  | lam b => match nodes[id]? with | some (.lam bid) => checkMatch nodes bid b | _ => false
  | app f a => match nodes[id]? with | some (.app fid aid) => checkMatch nodes fid f && checkMatch nodes aid a | _ => false
theorem checkMatch_sound {nodes : Array DNode} (hwf : dagWf nodes = true) : ∀ {t id}, checkMatch nodes id t = true → sem nodes id = t := by
  intro t; induction t with
  | var i => intro id h; simp only [checkMatch, beq_iff_eq] at h; exact sem_var h
  | lam b ih =>
    intro id h; simp only [checkMatch] at h; split at h
    · rename_i bid hnd; rw [sem_lam hwf hnd, ih h]
    · simp at h
  | app f a ihf iha =>
    intro id h; simp only [checkMatch] at h; cases hnd : nodes[id]? with | none => simp [hnd] at h | some nd =>
    rw [hnd] at h; cases nd <;> simp at h; rw [sem_app hwf hnd, ihf h.1, iha h.2]
def stepInfo (acc : Array (Bool × Bool)) (nd : DNode) : Bool × Bool :=
  let g (i : Nat) := acc[i]?.getD (false, false)
  match nd with | .var _ => (true, true) | .lam b => ((g b).1, false) | .app f a => let ok := (g f).2 && (g a).1; (ok, ok)
                | .liftN _ _ x => g x | .sub _ a b => let ok := (g a).2 && (g b).1; (ok, ok && (g b).2)
def computeInfoAux (nodes : Array DNode) : Nat → Array (Bool × Bool)
  | 0 => Array.mkEmpty nodes.size | k + 1 => let acc := computeInfoAux nodes k; acc.push (stepInfo acc (nodes[k]?.getD (.var 0)))
def computeInfo (nodes : Array DNode) : Array (Bool × Bool) := computeInfoAux nodes nodes.size
def InfoOk (nodes : Array DNode) (acc : Array (Bool × Bool)) : Prop :=
  ∀ i (hi : i < acc.size), (acc[i].1 = true → Normal (sem nodes i)) ∧ (acc[i].2 = true → Normal (sem nodes i) ∧ isLam (sem nodes i) = false)
theorem computeInfo_ok {nodes : Array DNode} (hwf : dagWf nodes = true) : ∀ k, k ≤ nodes.size → InfoOk nodes (computeInfoAux nodes k) ∧ (computeInfoAux nodes k).size = k := by
  intro k; induction k with
  | zero => intro _; exact ⟨fun _ hi => by simp [computeInfoAux] at hi, by simp [computeInfoAux]⟩
  | succ k ih =>
    intro hk; have hlt : k < nodes.size := by omega
    obtain ⟨hok, hsz⟩ := ih (by omega); refine ⟨fun i hi => ?_, by simp [computeInfoAux, hsz]⟩; simp only [computeInfoAux] at hi ⊢
    by_cases hlti : i < (computeInfoAux nodes k).size
    · simp only [Array.getElem_push_lt hlti]; exact hok i hlti
    · have heq : i = k := by simp only [Array.size_push, hsz] at hi; omega
      subst heq; have hnd : nodes[i]? = some nodes[i] := Array.getElem?_eq_getElem hlt; have hw := dagWf_at hwf hnd
      have hidx : ((computeInfoAux nodes i).push (stepInfo (computeInfoAux nodes i) (nodes[i]?.getD (.var 0))))[i] = stepInfo (computeInfoAux nodes i) nodes[i] := by
        simp only [hnd, Option.getD_some]; have he := Array.getElem_push_eq (xs := computeInfoAux nodes i) (x := stepInfo (computeInfoAux nodes i) nodes[i]); simpa [hsz] using he
      rw [hidx]
      have hget : ∀ j, j < i → (((computeInfoAux nodes i)[j]?.getD (false, false)).1 = true → Normal (sem nodes j)) ∧
          (((computeInfoAux nodes i)[j]?.getD (false, false)).2 = true → Normal (sem nodes j) ∧ isLam (sem nodes j) = false) := by
        intro j hj; have hj' : j < (computeInfoAux nodes i).size := by omega
        rw [Array.getElem?_eq_getElem hj']; exact hok j hj'
      cases hcur : nodes[i] with
      | var _ => rw [hcur] at hnd; simp only [stepInfo, sem_var hnd]; refine ⟨fun _ h => ?_, fun _ => ⟨fun h => ?_, rfl⟩⟩ <;> (rcases h with ⟨_, hb⟩; cases hb)
      | lam b => rw [hcur] at hnd hw; simp only [DNode.wf, decide_eq_true_eq] at hw; simp only [stepInfo, sem_lam hwf hnd]
                 exact ⟨fun h => fun ⟨_, hb⟩ => by cases hb with | body hb' => exact (hget b hw).1 h ⟨_, hb'⟩, fun h => by cases h⟩
      | app f a =>
        rw [hcur] at hnd hw; simp only [DNode.wf, Bool.and_eq_true, decide_eq_true_eq] at hw; simp only [stepInfo, sem_app hwf hnd, Bool.and_eq_true]
        have hf := hget f hw.1; have ha := hget a hw.2
        have hok_a : ((computeInfoAux nodes i)[f]?.getD (false, false)).2 = true ∧ ((computeInfoAux nodes i)[a]?.getD (false, false)).1 = true → Normal (app (sem nodes f) (sem nodes a)) :=
          fun ⟨hfn, han⟩ => neutral_app (hf.2 hfn).1 (fun b heq => by have := (hf.2 hfn).2; rw [heq] at this; cases this) (ha.1 han)
        exact ⟨hok_a, fun h => ⟨hok_a h, rfl⟩⟩
      | liftN c d x =>
        rw [hcur] at hnd hw; simp only [DNode.wf, decide_eq_true_eq] at hw; simp only [stepInfo, sem_liftN hwf hnd]; have hx := hget x hw
        exact ⟨fun h => normal_liftIter (hx.1 h), fun h => ⟨normal_liftIter (hx.2 h).1, by rw [isLam_liftIter]; exact (hx.2 h).2⟩⟩
      | sub sk a b =>
        rw [hcur] at hnd hw; simp only [DNode.wf, Bool.and_eq_true, decide_eq_true_eq] at hw; simp only [stepInfo, sem_sub hwf hnd, Bool.and_eq_true]
        have ha := hget a hw.1; have hb := hget b hw.2
        have hok_s : ((computeInfoAux nodes i)[a]?.getD (false, false)).2 = true ∧ ((computeInfoAux nodes i)[b]?.getD (false, false)).1 = true → Normal (subst sk (sem nodes a) (sem nodes b)) :=
          fun ⟨han, hbn⟩ ⟨_, hw'⟩ => (beta_subst_neutral_inv (ha.2 han).2 hw').elim (ha.2 han).1 (hb.1 hbn)
        exact ⟨hok_s, fun ⟨hs, hbn⟩ => ⟨hok_s hs, isLam_subst_false (ha.2 hs.1).2 (hb.2 hbn).2⟩⟩
inductive DStep where
  | refl (x : Nat) | trans (x y z : Nat) | lamC (x y : Nat) | appC (x y : Nat) | beta (x y : Nat) | liftC (x y : Nat) | subC (x y : Nat)
  | liftZero (x y : Nat) | liftVar (x y : Nat) | liftLam (x y : Nat) | liftApp (x y : Nat) | subVar (x y : Nat) | subLam (x y : Nat) | subApp (x y : Nat)
  deriving DecidableEq, Repr
abbrev Proved := Std.HashSet (Nat × Nat)
def ProvedOk (nodes : Array DNode) (p : Proved) : Prop := ∀ x y, (x, y) ∈ p → Steps (sem nodes x) (sem nodes y)
def checkStep (nodes : Array DNode) (p : Proved) : DStep → Option Proved
  | .refl x => some (p.insert (x, x))
  | .trans x y z => if p.contains (x, y) && p.contains (y, z) then some (p.insert (x, z)) else none
  | .lamC x y => match nodes[x]?, nodes[y]? with | some (.lam b), some (.lam b') => if p.contains (b, b') then some (p.insert (x, y)) else none | _, _ => none
  | .appC x y => match nodes[x]?, nodes[y]? with | some (.app f a), some (.app f' a') => if p.contains (f, f') && p.contains (a, a') then some (p.insert (x, y)) else none | _, _ => none
  | .beta x y => match nodes[x]?, nodes[y]? with | some (.app f a), some (.sub 0 a' b') => if a == a' && nodes[f]? == some (.lam b') then some (p.insert (x, y)) else none | _, _ => none
  | .liftC x y => match nodes[x]?, nodes[y]? with | some (.liftN c d u), some (.liftN c' d' u') => if c == c' && d == d' && p.contains (u, u') then some (p.insert (x, y)) else none | _, _ => none
  | .subC x y => match nodes[x]?, nodes[y]? with | some (.sub k a b), some (.sub k' a' b') => if k == k' && p.contains (a, a') && p.contains (b, b') then some (p.insert (x, y)) else none | _, _ => none
  | .liftZero x y => match nodes[x]? with | some (.liftN _ 0 u) => if u == y then some (p.insert (x, y)) else none | _ => none
  | .liftVar x y => match nodes[x]?, nodes[y]? with | some (.liftN c d u), some (.var j) => (match nodes[u]? with | some (.var i) => if (if i < c then i else i + d) == j then some (p.insert (x, y)) else none | _ => none) | _, _ => none
  | .liftLam x y => match nodes[x]?, nodes[y]? with | some (.liftN c d u), some (.lam r) => (match nodes[u]?, nodes[r]? with | some (.lam b), some (.liftN c' d' b') => if c' == c + 1 && d' == d && b' == b then some (p.insert (x, y)) else none | _, _ => none) | _, _ => none
  | .liftApp x y => match nodes[x]?, nodes[y]? with | some (.liftN c d u), some (.app rf ra) => (match nodes[u]?, nodes[rf]?, nodes[ra]? with | some (.app f a), some (.liftN c1 d1 f'), some (.liftN c2 d2 a') => if c1 == c && d1 == d && f' == f && c2 == c && d2 == d && a' == a then some (p.insert (x, y)) else none | _, _, _ => none) | _, _ => none
  | .subVar x y => match nodes[x]? with | some (.sub k a b) => (match nodes[b]? with | some (.var i) => if i < k then (if nodes[y]? == some (.var i) then some (p.insert (x, y)) else none) else if i == k then (if y == a then some (p.insert (x, y)) else none) else (if nodes[y]? == some (.var (i - 1)) then some (p.insert (x, y)) else none) | _ => none) | _ => none
  | .subLam x y => match nodes[x]?, nodes[y]? with | some (.sub k a b), some (.lam r) => (match nodes[b]?, nodes[r]? with | some (.lam body), some (.sub k' a' body') => if k' == k + 1 && body' == body && nodes[a']? == some (.liftN 0 1 a) then some (p.insert (x, y)) else none | _, _ => none) | _, _ => none
  | .subApp x y => match nodes[x]?, nodes[y]? with | some (.sub k a b), some (.app rf ra) => (match nodes[b]?, nodes[rf]?, nodes[ra]? with | some (.app f u), some (.sub k1 a1 f'), some (.sub k2 a2 u') => if k1 == k && a1 == a && f' == f && k2 == k && a2 == a && u' == u then some (p.insert (x, y)) else none | _, _, _ => none) | _, _ => none
private theorem provedOk_insert {nodes : Array DNode} {p : Proved} {x y : Nat} (hok : ProvedOk nodes p) (hxy : Steps (sem nodes x) (sem nodes y)) : ProvedOk nodes (p.insert (x, y)) := by
  intro a b hmem; rw [Std.HashSet.mem_insert] at hmem; rcases hmem with heq | hmem
  · simp only [beq_iff_eq, Prod.mk.injEq] at heq; rcases heq with ⟨rfl, rfl⟩; exact hxy
  · exact hok a b hmem
theorem checkStep_sound {nodes : Array DNode} (hwf : dagWf nodes = true) {p p' : Proved} {s : DStep} (hok : ProvedOk nodes p) (h : checkStep nodes p s = some p') : ProvedOk nodes p' := by
  cases s with
  | refl x => cases h; exact provedOk_insert hok .refl
  | trans x y z => simp only [checkStep] at h; split at h <;> simp at h; rename_i hc; subst h; simp only [Bool.and_eq_true, ← Std.HashSet.mem_iff_contains] at hc; exact provedOk_insert hok ((hok x y hc.1).trans (hok y z hc.2))
  | lamC x y => simp only [checkStep] at h; split at h <;> simp at h; rename_i b b' hx hy; obtain ⟨hc, rfl⟩ := h; exact provedOk_insert hok (by rw [sem_lam hwf hx, sem_lam hwf hy]; exact (hok b b' hc).context lam Beta.body)
  | appC x y => simp only [checkStep] at h; split at h <;> simp at h; rename_i f a f' a' hx hy; obtain ⟨⟨hf, ha⟩, rfl⟩ := h; exact provedOk_insert hok (by rw [sem_app hwf hx, sem_app hwf hy]; exact steps_app (hok f f' hf) (hok a a' ha))
  | beta x y => simp only [checkStep] at h; split at h <;> simp at h; rename_i f a a' b' hx hy; obtain ⟨⟨rfl, hf⟩, rfl⟩ := h; exact provedOk_insert hok (by rw [sem_app hwf hx, sem_lam hwf hf, sem_sub hwf hy]; exact .next .root .refl)
  | liftC x y => simp only [checkStep] at h; split at h <;> simp at h; rename_i c d u c' d' u' hx hy; obtain ⟨⟨⟨rfl, rfl⟩, hu⟩, rfl⟩ := h; exact provedOk_insert hok (by rw [sem_liftN hwf hx, sem_liftN hwf hy]; exact steps_liftIter (hok u u' hu))
  | subC x y => simp only [checkStep] at h; split at h <;> simp at h; rename_i k a b k' a' b' hx hy; obtain ⟨⟨⟨rfl, ha⟩, hb⟩, rfl⟩ := h; exact provedOk_insert hok (by rw [sem_sub hwf hx, sem_sub hwf hy]; exact steps_subst (hok a a' ha) (hok b b' hb))
  | liftZero x y => simp only [checkStep] at h; split at h <;> simp at h; rename_i c u hx; obtain ⟨rfl, rfl⟩ := h; exact provedOk_insert hok (by rw [sem_liftN hwf hx]; exact .refl)
  | liftVar x y => simp only [checkStep] at h; split at h <;> simp at h; rename_i c d u j hx hy; split at h <;> simp at h; rename_i i hu; obtain ⟨heq, rfl⟩ := h; exact provedOk_insert hok (by rw [sem_liftN hwf hx, sem_var hu, liftIter_var, heq, sem_var hy]; exact .refl)
  | liftLam x y => simp only [checkStep] at h; split at h <;> simp at h; rename_i c d u r hx hy; split at h <;> simp at h; rename_i b c' d' b' hu hr; obtain ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩ := h; exact provedOk_insert hok (by rw [sem_liftN hwf hx, sem_lam hwf hu, liftIter_lam, sem_lam hwf hy, sem_liftN hwf hr]; exact .refl)
  | liftApp x y => simp only [checkStep] at h; split at h <;> simp at h; rename_i c d u rf ra hx hy; split at h <;> simp at h; rename_i f a c1 d1 f' c2 d2 a' hu hrf hra; obtain ⟨⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩ := h; exact provedOk_insert hok (by rw [sem_liftN hwf hx, sem_app hwf hu, liftIter_app, sem_app hwf hy, sem_liftN hwf hrf, sem_liftN hwf hra]; exact .refl)
  | subVar x y =>
    simp only [checkStep] at h; split at h
    · rename_i k a b hx; split at h
      · rename_i i hb; by_cases hlt : i < k
        · simp only [hlt, ↓reduceIte] at h; split at h <;> simp at h; rename_i hy; subst h; exact provedOk_insert hok (by rw [sem_sub hwf hx, sem_var hb, subst]; simp [hlt, sem_var (eq_of_beq hy)]; exact .refl)
        · by_cases heq : i = k
          · subst heq; simp only [Nat.lt_irrefl, ↓reduceIte, beq_self_eq_true] at h; split at h <;> simp at h; rename_i hy; subst h; rw [eq_of_beq hy]; exact provedOk_insert hok (by rw [sem_sub hwf hx, sem_var hb, subst]; simp; exact .refl)
          · simp only [hlt, ↓reduceIte, beq_iff_eq, heq] at h; split at h <;> simp at h; rename_i hy; subst h; exact provedOk_insert hok (by rw [sem_sub hwf hx, sem_var hb, subst]; simp [hlt, heq, sem_var hy]; exact .refl)
      · simp at h
    · simp at h
  | subLam x y => simp only [checkStep] at h; split at h <;> simp at h; rename_i k a b r hx hy; split at h <;> simp at h; rename_i body k' a' body' hb hr; obtain ⟨⟨⟨rfl, rfl⟩, ha'⟩, rfl⟩ := h; exact provedOk_insert hok (by rw [sem_sub hwf hx, sem_lam hwf hb, subst, sem_lam hwf hy, sem_sub hwf hr, sem_liftN hwf ha']; exact .refl)
  | subApp x y => simp only [checkStep] at h; split at h <;> simp at h; rename_i k a b rf ra hx hy; split at h <;> simp at h; rename_i f u k1 a1 f' k2 a2 u' hb hrf hra; obtain ⟨⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩ := h; exact provedOk_insert hok (by rw [sem_sub hwf hx, sem_app hwf hb, subst, sem_app hwf hy, sem_sub hwf hrf, sem_sub hwf hra]; exact .refl)
structure DagCert where
  nodes : Array DNode
  rootId : Nat
  nfId : Nat
  steps : List DStep
def runSteps (nodes : Array DNode) (steps : List DStep) : Option Proved := steps.foldlM (checkStep nodes) {}
theorem runSteps_sound {nodes : Array DNode} (hwf : dagWf nodes = true) {steps : List DStep} {p : Proved} (h : runSteps nodes steps = some p) : ProvedOk nodes p := by
  unfold runSteps at h
  suffices ∀ (ss : List DStep) (init : Proved), ProvedOk nodes init → ss.foldlM (checkStep nodes) init = some p → ProvedOk nodes p
    from this steps {} (fun _ _ hm => by simp at hm) h
  intro ss; induction ss with
  | nil => intro init hok heq; cases heq; exact hok
  | cons s ss ih => intro init hok heq; simp only [List.foldlM_cons, Bind.bind, Option.bind] at heq; cases hs : checkStep nodes init s with | none => simp [hs] at heq | some mid => simp [hs] at heq; exact ih mid (checkStep_sound hwf hok hs) heq
def verifyDagCert (t : Term) (c : DagCert) : Bool :=
  if dagWf c.nodes && checkMatch c.nodes c.rootId t then
    match runSteps c.nodes c.steps with | none => false | some p => p.contains (c.rootId, c.nfId) && ((computeInfo c.nodes)[c.nfId]?.map Prod.fst == some true)
  else false
theorem verifyDagCert_sound {t : Term} {c : DagCert} (h : verifyDagCert t c = true) : HasNormalForm t := by
  unfold verifyDagCert at h; split at h
  · rename_i hcond; obtain ⟨hwf, hmatch⟩ := Bool.and_eq_true_iff.mp hcond
    cases hrs : runSteps c.nodes c.steps with | none => simp [hrs] at h | some p =>
      simp only [hrs, Bool.and_eq_true] at h; obtain ⟨hmem, hnorm⟩ := h; rw [← Std.HashSet.mem_iff_contains] at hmem
      have hp := runSteps_sound hwf hrs c.rootId c.nfId hmem; rw [checkMatch_sound hwf hmatch] at hp
      obtain ⟨hok, _⟩ := computeInfo_ok hwf c.nodes.size (Nat.le_refl _)
      cases hget : (computeInfo c.nodes)[c.nfId]? with | none => simp [hget] at hnorm | some ni =>
        simp only [hget, Option.map_some, beq_iff_eq, Option.some.injEq] at hnorm; have hlt := lt_size_of_some hget
        have heq : (computeInfo c.nodes)[c.nfId] = ni := by have := Array.getElem?_eq_getElem hlt; rw [hget] at this; exact Option.some.inj this.symm
        exact ⟨sem c.nodes c.nfId, hp, (hok c.nfId hlt).1 (heq ▸ hnorm)⟩
  · cases h
-- Compact string wire format (`nodes|root|nf|steps`) for O(N) parsing with zero AST recursion depth.
def parseNode (s : String) : Option DNode :=
  match s.splitOn "." with
  | ["v", i] => i.toNat?.map .var | ["l", b] => b.toNat?.map .lam
  | ["a", f, a] => do return .app (← f.toNat?) (← a.toNat?)
  | ["n", c, d, x] => do return .liftN (← c.toNat?) (← d.toNat?) (← x.toNat?)
  | ["s", k, a, b] => do return .sub (← k.toNat?) (← a.toNat?) (← b.toNat?) | _ => none
def parseStep (s : String) : Option DStep :=
  match s.splitOn "." with
  | ["r", x] => x.toNat?.map .refl | ["t", x, y, z] => do return .trans (← x.toNat?) (← y.toNat?) (← z.toNat?)
  | ["lc", x, y] => do return .lamC (← x.toNat?) (← y.toNat?) | ["ac", x, y] => do return .appC (← x.toNat?) (← y.toNat?)
  | ["b", x, y] => do return .beta (← x.toNat?) (← y.toNat?) | ["nc", x, y] => do return .liftC (← x.toNat?) (← y.toNat?)
  | ["sc", x, y] => do return .subC (← x.toNat?) (← y.toNat?) | ["nz", x, y] => do return .liftZero (← x.toNat?) (← y.toNat?)
  | ["nv", x, y] => do return .liftVar (← x.toNat?) (← y.toNat?) | ["nl", x, y] => do return .liftLam (← x.toNat?) (← y.toNat?)
  | ["na", x, y] => do return .liftApp (← x.toNat?) (← y.toNat?) | ["sv", x, y] => do return .subVar (← x.toNat?) (← y.toNat?)
  | ["sl", x, y] => do return .subLam (← x.toNat?) (← y.toNat?) | ["sa", x, y] => do return .subApp (← x.toNat?) (← y.toNat?) | _ => none
def parseDagCert (s : String) : Option DagCert := do
  match s.splitOn "|" with
  | [ns, rs, fs, ss] =>
    let nodes ← (if ns.isEmpty then [] else ns.splitOn ",").mapM parseNode
    let steps ← (if ss.isEmpty then [] else ss.splitOn ",").mapM parseStep
    return { nodes := nodes.toArray, rootId := ← rs.toNat?, nfId := ← fs.toNat?, steps := steps }
  | _ => none
def verifyBlcDagNorm (bits : String) (c : DagCert) : Bool :=
  match parseBlc bits with | some t => verifyDagCert t c | none => false
def verifyBlcDagNormWire (bits : String) (wire : String) : Bool :=
  match parseDagCert wire with | some c => verifyBlcDagNorm bits c | none => false
theorem verifyBlcDagNorm_sound {bits : String} {c : DagCert} (h : verifyBlcDagNorm bits c = true) : ∃ t, parseBlc bits = some t ∧ HasNormalForm t := by
  unfold verifyBlcDagNorm at h; cases hp : parseBlc bits with | none => simp [hp] at h | some t => simp [hp] at h; exact ⟨t, rfl, verifyDagCert_sound h⟩
theorem verifyBlcDagNormWire_sound {bits wire : String} (h : verifyBlcDagNormWire bits wire = true) : ∃ t, parseBlc bits = some t ∧ HasNormalForm t := by
  unfold verifyBlcDagNormWire at h; cases hp : parseDagCert wire with | none => simp [hp] at h | some c => simp [hp] at h; exact verifyBlcDagNorm_sound h
end Limb.Theory.DagNorm
