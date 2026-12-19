import Std.Data.HashSet
import Theory.EndoClassesCore

/-!
Core pure-beta semantic classes, DAG node representation, topological instantiation,
and step-level proof state for Demand-Normalization (`BDem`).

Split from `Theory.DemandNorm` to keep every module cleanly under 600 physical LOC.
Zero `sorry`, zero `axiom`, zero `partial`, standard Lean axioms only.
-/

deriving instance Hashable for Limb.Trap.Term

namespace Limb.Theory.DemandNorm
open Limb.Trap Limb.Trap.Term Limb.Verify Limb.Theory.SimpleTypes
open Limb.Theory.DecoratedChurch
open Limb.Theory.EndoClasses

-- ============================================================================
-- 1. Pure-Beta Semantic Classes, Closure & Core Lemmas
-- ============================================================================

inductive ClsAll : List Cls → List Term → Prop where
  | nil : ClsAll [] []
  | cons {C : Cls} {r : Term} {cs : List Cls} {rs : List Term} :
      C r → ClsAll cs rs → ClsAll (C :: cs) (r :: rs)

def ClsId : Cls := fun t => BetaConv t (lam (var 0))
def ClsApp (F A : Cls) : Cls := fun t => ∃ u v, F u ∧ A v ∧ BetaConv t (app u v)
def ClsAppH (cs : List Cls) : Cls := fun t =>
  ∃ rs : List Term, ClsAll cs rs ∧ BetaConv t (lam (appList (var 0) (rs.map (lift 0))))
def ClsAppList (A : Cls) : List Cls → Cls
  | [] => A
  | c :: cs => ClsAppList (ClsApp A c) cs

theorem closed_ClsId : ClosedCls ClsId := fun _ _ h hc => h.symm.trans hc
theorem closed_ClsApp (F A : Cls) : ClosedCls (ClsApp F A) :=
  fun _ _ h ⟨u, v, hu, hv, hc⟩ => ⟨u, v, hu, hv, h.symm.trans hc⟩
theorem closed_ClsAppH (cs : List Cls) : ClosedCls (ClsAppH cs) :=
  fun _ _ h ⟨rs, hf, hc⟩ => ⟨rs, hf, h.symm.trans hc⟩

theorem norm_ClsId : ClsNorm ClsId := fun _ hc =>
  hc.hasNormalForm_iff.mpr ⟨lam (var 0), .refl, fun ⟨_, s⟩ => by cases s with | body s' => exact normal_var 0 ⟨_, s'⟩⟩

theorem norm_ClsConst {C : Cls} (hC : ClsNorm C) : ClsNorm (ClsConst C) := by
  intro _ ⟨b, hb, hc⟩
  obtain ⟨nf, s, hnf⟩ := (hasNF_lift_iff 0 b).mpr (hC b hb)
  exact hc.hasNormalForm_iff.mpr ⟨lam nf, s.context lam Beta.body, fun ⟨_, st⟩ => by cases st with | body st' => exact hnf ⟨_, st'⟩⟩

theorem norm_ClsAppH {cs : List Cls} (hcs : ∀ C ∈ cs, ClsNorm C) : ClsNorm (ClsAppH cs) := by
  intro _ ⟨rs, hfor, hc⟩
  have hxs : ∀ x ∈ rs.map (lift 0), HasNormalForm x := by
    intro x hx; rw [List.mem_map] at hx; obtain ⟨r, hr, rfl⟩ := hx
    have hnr : HasNormalForm r := by
      clear hc
      induction hfor with
      | nil => cases hr
      | cons hCr _ ih =>
        rcases List.mem_cons.mp hr with rfl | hm
        · exact hcs _ (List.mem_cons_self ..) _ hCr
        · exact ih (fun C' hC' => hcs C' (List.mem_cons_of_mem _ hC')) hm
    exact (hasNF_lift_iff 0 r).mpr hnr
  obtain ⟨nf, s, hnf⟩ := (var_in_ClsS 0).2 (rs.map (lift 0)) hxs
  exact hc.hasNormalForm_iff.mpr ⟨lam nf, s.context lam Beta.body, fun ⟨_, st⟩ => by cases st with | body st' => exact hnf ⟨_, st'⟩⟩

theorem sub_app_congr {F1 F2 A1 A2 : Cls} (hF : SubCls F1 F2) (hA : SubCls A1 A2) :
    SubCls (ClsApp F1 A1) (ClsApp F2 A2) :=
  fun _ ⟨u, v, hu, hv, hc⟩ => ⟨u, v, hF u hu, hA v hv, hc⟩

theorem sub_app_atom {A : Cls} (hA : ClsNorm A) : SubCls (ClsApp ClsS A) ClsS :=
  fun _ ⟨u, v, hu, hv, hc⟩ => closed_ClsS _ _ hc.symm (cls_S_app hA u v hu hv)

theorem sub_app_const {C A : Cls} (hC : ClosedCls C) : SubCls (ClsApp (ClsConst C) A) C := by
  intro _ ⟨u, v, ⟨b, hb, hcu⟩, _, hc⟩
  have h1 : BetaConv (app u v) (app (lam (lift 0 b)) v) := hcu.app_congr (.refl v)
  have h2 : BetaConv (app (lam (lift 0 b)) v) b := by
    have hbeta : Beta (app (lam (lift 0 b)) v) (subst 0 v (lift 0 b)) := .root
    rw [sub_lift b v 0] at hbeta
    exact .of_steps (.next hbeta .refl)
  exact hC _ _ (hc.trans (h1.trans h2)).symm hb

theorem sub_app_id {A : Cls} (hA : ClosedCls A) : SubCls (ClsApp ClsId A) A := by
  intro _ ⟨u, v, hcu, hv, hc⟩
  have h1 : BetaConv (app u v) (app (lam (var 0)) v) := hcu.app_congr (.refl v)
  have h2 : BetaConv (app (lam (var 0)) v) v := .of_steps (.next .root .refl)
  exact hA _ _ (hc.trans (h1.trans h2)).symm hv

theorem appList_in_clsAppList {A : Cls} {cs : List Cls} {u : Term} {rs : List Term}
    (hA : ClosedCls A) (hu : A u) (hfor : ClsAll cs rs) :
    ClsAppList A cs (appList u rs) := by
  induction hfor generalizing A u with
  | nil => exact hu
  | @cons C r cs' rs' hCr _ ih =>
    exact ih (closed_ClsApp A C) ⟨u, r, hu, hCr, .refl _⟩

theorem sub_app_appH {cs : List Cls} {A : Cls} (hA : ClosedCls A) :
    SubCls (ClsApp (ClsAppH cs) A) (ClsAppList A cs) := by
  intro t ⟨u, v, ⟨rs, hfor, hcu⟩, hv, hc⟩
  have h1 : BetaConv (app u v) (app (lam (appList (var 0) (rs.map (lift 0)))) v) :=
    hcu.app_congr (.refl v)
  have h2 : BetaConv (app (lam (appList (var 0) (rs.map (lift 0)))) v) (appList v rs) := by
    have hsub : subst 0 v (appList (var 0) (rs.map (lift 0))) = appList v rs := by
      rw [subst_appList, List.map_map]; simp only [subst, Nat.lt_irrefl, ↓reduceIte]
      congr 1; clear hfor hcu hc h1
      induction rs with
      | nil => rfl
      | cons r rt ih => simp only [List.map_cons, Function.comp, sub_lift, ih]
    rw [← hsub]; exact .of_steps (.next .root .refl)
  have hcl : ClosedCls (ClsAppList A cs) := by
    clear hv hfor hcu hc h1 h2; induction cs generalizing A with
    | nil => exact hA
    | cons c cs' ih => exact ih (closed_ClsApp A c)
  exact hcl _ _ (hc.trans (h1.trans h2)).symm (appList_in_clsAppList hA hv hfor)

theorem subst0_psub_shift (v : Term) (σ : Nat → Term) (b : Term) :
    subst 0 v (psub (shiftSub σ) b) = psub (consSub v σ) b := by
  rw [subst_psub]; congr 1; funext i; cases i with
  | zero => simp [shiftSub, consSub, subst]
  | succ j => simp only [shiftSub, consSub]; exact sub_lift (σ j) v 0

theorem psub_var_id (t : Term) : psub Term.var t = t := by
  induction t with
  | var _ => rfl
  | lam b ih =>
    simp only [psub]; congr 1
    have : shiftSub Term.var = Term.var := by funext i; cases i <;> rfl
    rw [this, ih]
  | app _ _ ihf iha => simp only [psub, ihf, iha]

theorem psub_env_irrel (d : Nat) (σ τ : Nat → Term) (t : Term)
    (h : ∀ k, hasFreeAt (d + k) t = true → σ (d + k) = τ (d + k))
    (hlt : ∀ i, i < d → σ i = τ i) : psub σ t = psub τ t := by
  induction t generalizing d σ τ with
  | var i =>
    simp only [psub]
    by_cases hi : i < d
    · exact hlt i hi
    · have hk : i = d + (i - d) := by omega
      rw [hk]; apply h (i - d); rw [← hk]; simp [hasFreeAt]
  | lam b ih =>
    simp only [psub]; congr 1
    refine ih (d + 1) (shiftSub σ) (shiftSub τ) (fun k hk => ?_) (fun i hi => ?_)
    · have h1 : d + 1 + k = (d + k) + 1 := by omega
      rw [h1]; simp only [shiftSub]; congr 1
      apply h k; simp only [hasFreeAt] at hk ⊢; rwa [h1] at hk
    · cases i with
      | zero => rfl
      | succ j => simp only [shiftSub]; congr 1; exact hlt j (by omega)
  | app f a ihf iha =>
    simp only [psub]
    have hf := ihf d σ τ (fun k hk => h k (by simp [hasFreeAt, hk])) hlt
    have ha := iha d σ τ (fun k hk => h k (by simp [hasFreeAt, hk])) hlt
    rw [hf, ha]

theorem psub_cons_lift (v : Term) (σ : Nat → Term) (u : Term) :
    psub (consSub v σ) (lift 0 u) = psub σ u := by
  suffices ∀ (k : Nat) (τ1 τ2 : Nat → Term),
      (∀ i, τ1 (if i < k then i else i + 1) = τ2 i) → ∀ w, psub τ1 (lift k w) = psub τ2 w from
    this 0 (consSub v σ) σ (fun _ => rfl) u
  intro k τ1 τ2 hτ w
  induction w generalizing k τ1 τ2 with
  | var i => simp only [lift, psub]; exact hτ i
  | lam _ ih =>
    simp only [lift, psub]; congr 1
    refine ih (k + 1) (shiftSub τ1) (shiftSub τ2) (fun i => ?_)
    cases i with
    | zero => simp [shiftSub]
    | succ j =>
      by_cases hj : j < k
      · have h1' : j + 1 < k + 1 := Nat.succ_lt_succ hj
        simp only [h1', ↓reduceIte, shiftSub]; have h2 := hτ j; simp only [hj, ↓reduceIte] at h2; rw [h2]
      · have h1' : ¬(j + 1 < k + 1) := mt Nat.lt_of_succ_lt_succ hj
        simp only [h1', ↓reduceIte, shiftSub]; have h2 := hτ j; simp only [hj, ↓reduceIte] at h2; rw [h2]
  | app _ _ ihf iha => simp only [lift, psub, ihf k τ1 τ2 hτ, iha k τ1 τ2 hτ]

theorem psub_cons_dropVar (v : Term) (σ : Nat → Term) (b : Term) (hfree : hasFreeAt 0 b = false) :
    psub (consSub v σ) b = psub σ (dropVar 0 b) := by
  have h1 := psub_cons_lift v σ (dropVar 0 b)
  rwa [lift_dropVar 0 b hfree] at h1

theorem psub_appList (σ : Nat → Term) (u : Term) (xs : List Term) :
    psub σ (appList u xs) = appList (psub σ u) (xs.map (psub σ)) := by
  induction xs generalizing u with
  | nil => rfl
  | cons x _ ih => simp only [appList, List.map_cons, ih, psub]

-- ============================================================================
-- 2. DAG Node Table, Topological Instantiation & Proof Steps
-- ============================================================================

inductive DCode where
  | atom
  | id
  | const (y : Nat)
  | appH (rs : List Nat)
  | lam (body : Term) (env : List Nat)
  | app (f a : Nat)
  deriving DecidableEq, Hashable

def DCode.wf (i : Nat) : DCode → Bool
  | .atom | .id => true
  | .const y => y < i
  | .appH rs => rs.all (· < i)
  | .lam _ env => env.all (· < i)
  | .app f a => f < i && a < i

def nodesWf (nodes : Array DCode) : Bool :=
  (List.range nodes.size).all fun i => match nodes[i]? with | some c => c.wf i | none => false

theorem nodesWf_at {nodes : Array DCode} (hwf : nodesWf nodes = true) {i : Nat} {c : DCode}
    (hget : nodes[i]? = some c) : c.wf i = true := by
  have hlt := lt_of_getElem?_some hget
  unfold nodesWf at hwf; rw [List.all_eq_true] at hwf
  have := hwf i (List.mem_range.mpr hlt); rwa [hget] at this

def dsem (nodes : Array DCode) (i : Nat) : Cls :=
  match nodes[i]? with
  | none => fun _ => False
  | some .atom => ClsS
  | some .id => ClsId
  | some (.const y) => if _ : y < i then ClsConst (dsem nodes y) else fun _ => False
  | some (.appH rs) => ClsAppH (rs.map fun r => if _ : r < i then dsem nodes r else fun _ => False)
  | some (.lam b env) => ClsLam b (env.map fun e => if _ : e < i then dsem nodes e else fun _ => False)
  | some (.app f a) => if _ : f < i ∧ a < i then ClsApp (dsem nodes f) (dsem nodes a) else fun _ => False
termination_by i

theorem dsem_atom_eq (nodes : Array DCode) {i : Nat} (hget : nodes[i]? = some .atom) :
    dsem nodes i = ClsS := by rw [dsem, hget]

theorem dsem_id_eq (nodes : Array DCode) {i : Nat} (hget : nodes[i]? = some .id) :
    dsem nodes i = ClsId := by rw [dsem, hget]

theorem dsem_const_eq (nodes : Array DCode) (hwf : nodesWf nodes = true) {i y : Nat}
    (hget : nodes[i]? = some (.const y)) : dsem nodes i = ClsConst (dsem nodes y) := by
  have hw := nodesWf_at hwf hget
  simp only [DCode.wf, decide_eq_true_eq] at hw; rw [dsem, hget]; dsimp only; exact dite_eq_left hw

theorem dsem_app_eq (nodes : Array DCode) (hwf : nodesWf nodes = true) {i f a : Nat}
    (hget : nodes[i]? = some (.app f a)) : dsem nodes i = ClsApp (dsem nodes f) (dsem nodes a) := by
  have hw := nodesWf_at hwf hget
  simp only [DCode.wf, Bool.and_eq_true, decide_eq_true_eq] at hw; rw [dsem, hget]; dsimp only; exact dite_eq_left hw

theorem dsem_lam_eq (nodes : Array DCode) (hwf : nodesWf nodes = true) {i : Nat} {b : Term} {env : List Nat}
    (hget : nodes[i]? = some (.lam b env)) : dsem nodes i = ClsLam b (env.map (dsem nodes)) := by
  have hw := nodesWf_at hwf hget
  simp only [DCode.wf, List.all_eq_true, decide_eq_true_eq] at hw
  rw [dsem, hget]; dsimp only; congr 1
  exact List.map_congr_left fun e he => dite_eq_left (hw e he)

theorem dsem_appH_eq (nodes : Array DCode) (hwf : nodesWf nodes = true) {i : Nat} {rs : List Nat}
    (hget : nodes[i]? = some (.appH rs)) : dsem nodes i = ClsAppH (rs.map (dsem nodes)) := by
  have hw := nodesWf_at hwf hget
  simp only [DCode.wf, List.all_eq_true, decide_eq_true_eq] at hw
  rw [dsem, hget]; dsimp only; congr 1
  exact List.map_congr_left fun r hr => dite_eq_left (hw r hr)

theorem dsem_closed (nodes : Array DCode) (hwf : nodesWf nodes = true) :
    ∀ i, i < nodes.size → ClosedCls (dsem nodes i) := by
  intro i hlt
  have hget : nodes[i]? = some nodes[i] := Array.getElem?_eq_getElem hlt
  cases hc : nodes[i] with
  | atom => rw [hc] at hget; rw [dsem_atom_eq nodes hget]; exact closed_ClsS
  | id => rw [hc] at hget; rw [dsem_id_eq nodes hget]; exact closed_ClsId
  | const y => rw [hc] at hget; rw [dsem_const_eq nodes hwf hget]; exact closed_ClsConst _
  | appH rs => rw [hc] at hget; rw [dsem_appH_eq nodes hwf hget]; exact closed_ClsAppH _
  | lam b env => rw [hc] at hget; rw [dsem_lam_eq nodes hwf hget]; exact closed_ClsLam _ _
  | app f a => rw [hc] at hget; rw [dsem_app_eq nodes hwf hget]; exact closed_ClsApp _ _

def isSub (subs : Std.HashSet (Nat × Nat)) (a b : Nat) : Bool :=
  a == b || subs.contains (a, b)

theorem isSub_sound (nodes : Array DCode) (subs : Std.HashSet (Nat × Nat))
    (hSubs : ∀ p, subs.contains p = true → SubCls (dsem nodes p.1) (dsem nodes p.2))
    {a b : Nat} (h : isSub subs a b = true) : SubCls (dsem nodes a) (dsem nodes b) := by
  simp only [isSub, Bool.or_eq_true, beq_iff_eq] at h
  rcases h with rfl | hs
  · exact fun _ hx => hx
  · exact hSubs (a, b) hs

def checkInst (nodes : Array DCode) (subs : Std.HashSet (Nat × Nat))
    (env : List Nat) (t : Term) (id : Nat) : Bool :=
  match t with
  | .var k =>
    match env[k]? with
    | some v => isSub subs v id
    | none => false
  | .lam b =>
    match nodes[id]? with
    | some (.lam b' env') =>
      b == b' && env'.length ≤ env.length &&
      (List.range env'.length).all fun k =>
        if hasFreeAt (k + 1) b then
          match env[k]?, env'[k]? with
          | some v, some v' => isSub subs v v'
          | _, _ => false
        else
          match env'[k]? with
          | some v' => nodes[v']? == some .atom
          | none => false
    | some .id => b == var 0
    | _ => false
  | .app f a =>
    match nodes[id]? with
    | some (.app fId aId) => checkInst nodes subs env f fId && checkInst nodes subs env a aId
    | _ => false

theorem checkInst_sound (nodes : Array DCode) (hwf : nodesWf nodes = true)
    (subs : Std.HashSet (Nat × Nat))
    (hSubs : ∀ p, subs.contains p = true → SubCls (dsem nodes p.1) (dsem nodes p.2))
    (env : List Nat) (t : Term) (id : Nat) (hchk : checkInst nodes subs env t id = true) :
    ∀ σ : Nat → Term, (∀ i e, env[i]? = some e → dsem nodes e (σ i)) →
      dsem nodes id (psub σ t) := by
  induction t generalizing id with
  | var k =>
    intro σ hσ; simp only [checkInst] at hchk
    cases he : env[k]? with
    | none => simp [he] at hchk
    | some v => simp only [he] at hchk; exact isSub_sound nodes subs hSubs hchk _ (hσ k v he)
  | lam b =>
    intro σ hσ; simp only [checkInst] at hchk
    cases hn : nodes[id]? with
    | none => simp [hn] at hchk
    | some c =>
      rw [hn] at hchk
      cases c with
      | id =>
        simp only [beq_iff_eq] at hchk; subst hchk
        rw [dsem_id_eq nodes hn]; simp only [psub, shiftSub]; exact .refl _
      | lam b' env' =>
        simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true] at hchk
        obtain ⟨⟨rfl, hlen⟩, hall⟩ := hchk
        rw [dsem_lam_eq nodes hwf hn]
        refine ⟨fun k => if hasFreeAt (k + 1) b then σ k else var 0, ?_, ?_⟩
        · intro i C hi
          rw [List.getElem?_map] at hi
          cases he' : env'[i]? with
          | none => simp [he'] at hi
          | some v' =>
            simp only [he', Option.map_some, Option.some.injEq] at hi; subst hi
            have hilt : i < env'.length := by
              by_cases h : i < env'.length; exact h; rw [List.getElem?_eq_none (by omega)] at he'; cases he'
            have hstep := hall i (List.mem_range.mpr hilt)
            by_cases hfree : hasFreeAt (i + 1) b = true
            · simp only [hfree, ↓reduceIte, he'] at hstep ⊢
              have hilt2 : i < env.length := Nat.lt_of_lt_of_le hilt hlen
              have he : env[i]? = some env[i] := List.getElem?_eq_getElem hilt2
              rw [he] at hstep
              exact isSub_sound nodes subs hSubs hstep _ (hσ i env[i] he)
            · simp only [hfree, Bool.false_eq_true, ↓reduceIte, he', beq_iff_eq] at hstep ⊢
              rw [dsem_atom_eq nodes hstep]; exact var_in_ClsS 0
        · simp only [psub]
          have heq : psub (shiftSub σ) b = psub (shiftSub (fun k => if hasFreeAt (k + 1) b then σ k else var 0)) b := by
            refine psub_env_irrel 1 _ _ b (fun k hk => ?_) (fun i hi => by cases i with | zero => rfl | succ _ => omega)
            have h1 : 1 + k = k + 1 := by omega
            rw [h1]; simp only [shiftSub]; rw [h1] at hk; simp [hk]
          rw [heq]; exact .refl _
      | _ => simp at hchk
  | app f a ihf iha =>
    intro σ hσ; simp only [checkInst] at hchk
    cases hn : nodes[id]? with
    | none => simp [hn] at hchk
    | some c =>
      rw [hn] at hchk
      cases c with
      | app fId aId =>
        simp only [Bool.and_eq_true] at hchk
        rw [dsem_app_eq nodes hwf hn]
        exact ⟨psub σ f, psub σ a, ihf fId hchk.1 σ hσ, iha aId hchk.2 σ hσ, .refl _⟩
      | _ => simp at hchk

def checkAppChainAux (nodes : Array DCode) (acc : Nat) : List Nat → Nat → Bool
  | [], target => acc == target
  | r :: rs, target =>
    match nodes[target]? with
    | some (.app f a) => a == r && checkAppChainAux nodes acc rs f
    | _ => false

theorem checkAppChainAux_sound (nodes : Array DCode) (hwf : nodesWf nodes = true)
    (acc : Nat) (revRs : List Nat) (target : Nat)
    (h : checkAppChainAux nodes acc revRs target = true) :
    SubCls (ClsAppList (dsem nodes acc) (revRs.reverse.map (dsem nodes))) (dsem nodes target) := by
  induction revRs generalizing target with
  | nil => simp only [checkAppChainAux, beq_iff_eq] at h; subst h; exact fun _ hx => hx
  | cons r rs' ih =>
    simp only [checkAppChainAux] at h
    cases hn : nodes[target]? with
    | none => simp [hn] at h
    | some c =>
      rw [hn] at h; cases c <;> simp at h
      rename_i f a; obtain ⟨rfl, hrest⟩ := h
      rw [dsem_app_eq nodes hwf hn]
      have hprev := ih f hrest
      have happ : ClsAppList (dsem nodes acc) ((a :: rs').reverse.map (dsem nodes)) =
          ClsApp (ClsAppList (dsem nodes acc) (rs'.reverse.map (dsem nodes))) (dsem nodes a) := by
        clear hprev hrest hn
        rw [List.reverse_cons, List.map_append, List.map_singleton]
        suffices ∀ (X : Cls) (xs : List Cls) (c : Cls), ClsAppList X (xs ++ [c]) = ClsApp (ClsAppList X xs) c from this _ _ _
        intro X xs c; induction xs generalizing X with
        | nil => rfl
        | cons y ys ihy => exact ihy (ClsApp X y)
      rw [happ]
      exact sub_app_congr hprev (fun _ hx => hx)

def extractHeadAppArgs : Term → Option (List Term)
  | .var 0 => some []
  | .app f a =>
    if hasFreeAt 0 a then none
    else (extractHeadAppArgs f).map (· ++ [a])
  | _ => none

theorem extractHeadAppArgs_sound {t : Term} {es : List Term}
    (h : extractHeadAppArgs t = some es) :
    t = appList (var 0) es ∧ ∀ e ∈ es, hasFreeAt 0 e = false := by
  induction t generalizing es with
  | var i =>
    cases i with
    | zero => simp [extractHeadAppArgs] at h; subst h; exact ⟨rfl, fun _ hm => by cases hm⟩
    | succ _ => simp [extractHeadAppArgs] at h
  | lam _ => simp [extractHeadAppArgs] at h
  | app f a ihf _ =>
    simp only [extractHeadAppArgs] at h
    split at h
    · cases h
    · rename_i hfree
      cases he : extractHeadAppArgs f with
      | none => simp [he] at h
      | some es' =>
        simp only [he, Option.map_some, Option.some.injEq] at h; subst h
        obtain ⟨hf, hall⟩ := ihf he
        refine ⟨by rw [hf, appList_append]; rfl, fun e hm => ?_⟩
        rw [List.mem_append, List.mem_singleton] at hm
        rcases hm with hm | rfl
        · exact hall e hm
        · exact Bool.eq_false_iff.mpr hfree

inductive DStep where
  | subTrans (a b c : Nat)
  | subAppCongr (appId f' a' appId' : Nat)
  | subAppAtom (appId atomId : Nat)
  | subAppConst (appId y : Nat)
  | subAppId (appId a : Nat)
  | subAppAppH (appId target : Nat)
  | subAppLam (appId resId : Nat)
  | subAppLamDrop (appId resId : Nat)
  | subLamConst (lamId constId bodyId : Nat)
  | subLamAppH (lamId appHId : Nat) (eIds : List Nat)
  | normBase (id : Nat)
  | normConst (id : Nat)
  | normAppH (id : Nat)
  | normLam (id bodyId : Nat)
  | normBySub (id target : Nat)

structure CheckSt where
  subs : Std.HashSet (Nat × Nat) := {}
  norms : Std.HashSet Nat := {}

def checkStep (nodes : Array DCode) (st : CheckSt) : DStep → Option CheckSt
  | .subTrans a b c =>
    if isSub st.subs a b && isSub st.subs b c then some { st with subs := st.subs.insert (a, c) } else none
  | .subAppCongr appId f' a' appId' =>
    match nodes[appId]?, nodes[appId']? with
    | some (.app f a), some (.app f2 a2) =>
      if f2 == f' && a2 == a' && isSub st.subs f f' && isSub st.subs a a' then
        some { st with subs := st.subs.insert (appId, appId') }
      else none
    | _, _ => none
  | .subAppAtom appId atomId =>
    match nodes[appId]?, nodes[atomId]? with
    | some (.app f a), some .atom =>
      if isSub st.subs f atomId && st.norms.contains a then
        some { st with subs := st.subs.insert (appId, atomId) }
      else none
    | _, _ => none
  | .subAppConst appId y =>
    match nodes[appId]? with
    | some (.app f _) =>
      match nodes[f]? with
      | some (.const y') => if y' == y then some { st with subs := st.subs.insert (appId, y) } else none
      | _ => none
    | _ => none
  | .subAppId appId a =>
    match nodes[appId]? with
    | some (.app f a') =>
      if a' == a && nodes[f]? == some .id then some { st with subs := st.subs.insert (appId, a) } else none
    | _ => none
  | .subAppAppH appId target =>
    match nodes[appId]? with
    | some (.app f a) =>
      match nodes[f]? with
      | some (.appH rs) =>
        if checkAppChainAux nodes a rs.reverse target then some { st with subs := st.subs.insert (appId, target) } else none
      | _ => none
    | _ => none
  | .subAppLam appId resId =>
    match nodes[appId]? with
    | some (.app f a) =>
      match nodes[f]? with
      | some (.lam b env) =>
        if resId < nodes.size && checkInst nodes st.subs (a :: env) b resId then
          some { st with subs := st.subs.insert (appId, resId) }
        else none
      | _ => none
    | _ => none
  | .subAppLamDrop appId resId =>
    match nodes[appId]? with
    | some (.app f _) =>
      match nodes[f]? with
      | some (.lam b env) =>
        if !hasFreeAt 0 b && resId < nodes.size && checkInst nodes st.subs env (dropVar 0 b) resId then
          some { st with subs := st.subs.insert (appId, resId) }
        else none
      | _ => none
    | _ => none
  | .subLamConst lamId constId bodyId =>
    match nodes[lamId]?, nodes[constId]? with
    | some (.lam b env), some (.const y) =>
      if !hasFreeAt 0 b && checkInst nodes st.subs env (dropVar 0 b) bodyId && isSub st.subs bodyId y then
        some { st with subs := st.subs.insert (lamId, constId) }
      else none
    | _, _ => none
  | .subLamAppH lamId appHId eIds =>
    match nodes[lamId]?, nodes[appHId]? with
    | some (.lam b env), some (.appH rs) =>
      match extractHeadAppArgs b with
      | some es =>
        if es.length == eIds.length && eIds.length == rs.length &&
           ((es.zip eIds).all fun (e, eid) => checkInst nodes st.subs env (dropVar 0 e) eid) &&
           ((eIds.zip rs).all fun (eid, r) => isSub st.subs eid r) then
          some { st with subs := st.subs.insert (lamId, appHId) }
        else none
      | none => none
    | _, _ => none
  | .normBase id =>
    match nodes[id]? with
    | some .atom | some .id => some { st with norms := st.norms.insert id }
    | _ => none
  | .normConst id =>
    match nodes[id]? with
    | some (.const y) => if st.norms.contains y then some { st with norms := st.norms.insert id } else none
    | _ => none
  | .normAppH id =>
    match nodes[id]? with
    | some (.appH rs) => if rs.all (st.norms.contains ·) then some { st with norms := st.norms.insert id } else none
    | _ => none
  | .normLam id bodyId =>
    match nodes[id]? with
    | some (.lam b env) =>
      if st.norms.contains bodyId && nodes[0]? == some .atom && checkInst nodes st.subs (0 :: env) b bodyId then
        some { st with norms := st.norms.insert id }
      else none
    | _ => none
  | .normBySub id target =>
    if isSub st.subs id target && st.norms.contains target then some { st with norms := st.norms.insert id } else none

def StateOk (nodes : Array DCode) (st : CheckSt) : Prop :=
  (∀ p, st.subs.contains p = true → SubCls (dsem nodes p.1) (dsem nodes p.2)) ∧
  (∀ i, st.norms.contains i = true → ClsNorm (dsem nodes i))

theorem stateOk_insert_sub {nodes st a b} (hok : StateOk nodes st)
    (h : SubCls (dsem nodes a) (dsem nodes b)) : StateOk nodes { st with subs := st.subs.insert (a, b) } := by
  refine ⟨fun p hp => ?_, hok.2⟩
  rw [Std.HashSet.contains_insert] at hp
  simp only [Bool.or_eq_true, beq_iff_eq] at hp
  rcases hp with rfl | hprev
  · exact h
  · exact hok.1 p hprev

theorem stateOk_insert_norm {nodes st i} (hok : StateOk nodes st)
    (h : ClsNorm (dsem nodes i)) : StateOk nodes { st with norms := st.norms.insert i } := by
  refine ⟨hok.1, fun j hj => ?_⟩
  rw [Std.HashSet.contains_insert] at hj
  simp only [Bool.or_eq_true, beq_iff_eq] at hj
  rcases hj with rfl | hprev
  · exact h
  · exact hok.2 j hprev

end Limb.Theory.DemandNorm
