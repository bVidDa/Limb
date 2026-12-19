import Std.Data.HashMap
import Theory.DemandNormCore

/-!
Pure-beta (zero eta) compute-then-check Demand-Normalization verifier (`BDem`).
Certifies closure-interned eager demand evaluation (`demand_norm` / `positivos501`):
- `Atom` (`ClsS`), `Id` (`λx. x`), `Const y` (`λ_. y` with lazy erasure),
  `ApplyHead rs` (`λx. x r₁ ... rₖ`), `Lam body env` (`ClsLam`), `App f a` (`ClsApp`).
- Wire format: `BDem <bits> <fuel>` (~60 bytes, zero witness bloat).
- Exports `verifyBlcDemand`, `verifyBlcDemandLine`, `verifyBlcDemand_sound`, `verifyBlcDemandLine_sound`.
- Zero `sorry`, zero `axiom`, zero `partial`, zero warnings, standard Lean axioms only.
-/

namespace Limb.Theory.DemandNorm
open Limb.Trap Limb.Trap.Term Limb.Verify Limb.Theory.SimpleTypes
open Limb.Theory.DecoratedChurch
open Limb.Theory.EndoClasses

-- ============================================================================
-- 1. Step & Certificate Verification Soundness
-- ============================================================================

theorem checkStep_sound {nodes : Array DCode} (hwf : nodesWf nodes = true)
    {st st' : CheckSt} {step : DStep} (hok : StateOk nodes st)
    (h : checkStep nodes st step = some st') : StateOk nodes st' := by
  cases step with
  | subTrans a b c =>
    simp only [checkStep, Bool.and_eq_true] at h; split at h
    · rename_i hcond; cases h
      exact stateOk_insert_sub hok fun _ hx =>
        isSub_sound nodes st.subs hok.1 hcond.2 _ (isSub_sound nodes st.subs hok.1 hcond.1 _ hx)
    · cases h
  | subAppCongr appId f' a' appId' =>
    simp only [checkStep] at h
    cases h1 : nodes[appId]? with | none => simp [h1] at h | some c1 =>
    cases h2 : nodes[appId']? with | none => simp [h1, h2] at h | some c2 =>
    rw [h1, h2] at h; cases c1 <;> cases c2 <;> simp at h
    rename_i f a f2 a2; obtain ⟨⟨⟨⟨rfl, rfl⟩, hsf⟩, hsa⟩, rfl⟩ := h
    exact stateOk_insert_sub hok (by
      rw [dsem_app_eq nodes hwf h1, dsem_app_eq nodes hwf h2]
      exact sub_app_congr (isSub_sound nodes st.subs hok.1 hsf) (isSub_sound nodes st.subs hok.1 hsa))
  | subAppAtom appId atomId =>
    simp only [checkStep] at h
    cases h1 : nodes[appId]? with | none => simp [h1] at h | some c1 =>
    cases h2 : nodes[atomId]? with | none => simp [h1, h2] at h | some c2 =>
    rw [h1, h2] at h; cases c1 <;> cases c2 <;> simp at h
    rename_i f a; obtain ⟨⟨hsf, hna⟩, rfl⟩ := h
    exact stateOk_insert_sub hok (by
      rw [dsem_app_eq nodes hwf h1, dsem_atom_eq nodes h2]
      have hf : SubCls (dsem nodes f) ClsS := by
        have := isSub_sound nodes st.subs hok.1 hsf; rwa [dsem_atom_eq nodes h2] at this
      exact fun t ht => sub_app_atom (hok.2 a hna) t (sub_app_congr hf (fun _ hx => hx) t ht))
  | subAppConst appId y0 =>
    simp only [checkStep] at h
    cases h1 : nodes[appId]? with | none => simp [h1] at h | some c1 =>
    rw [h1] at h; cases c1 <;> simp at h
    rename_i f a; cases h2 : nodes[f]? with | none => simp [h2] at h | some c2 =>
    rw [h2] at h; cases c2 <;> simp at h
    rename_i y'; obtain ⟨rfl, rfl⟩ := h
    have hyLt : y' < nodes.size := by
      have hfLt := lt_of_getElem?_some h2
      have hw := nodesWf_at hwf h2
      simp only [DCode.wf, decide_eq_true_eq] at hw; omega
    exact stateOk_insert_sub hok (by
      rw [dsem_app_eq nodes hwf h1, dsem_const_eq nodes hwf h2]
      exact sub_app_const (dsem_closed nodes hwf y' hyLt))
  | subAppId appId a0 =>
    simp only [checkStep] at h
    cases h1 : nodes[appId]? with | none => simp [h1] at h | some c1 =>
    rw [h1] at h; cases c1 <;> simp at h
    rename_i f a'; obtain ⟨⟨rfl, h2⟩, rfl⟩ := h
    have haLt : a' < nodes.size := by
      have hlt := lt_of_getElem?_some h1
      have hw := nodesWf_at hwf h1
      simp only [DCode.wf, Bool.and_eq_true, decide_eq_true_eq] at hw; omega
    exact stateOk_insert_sub hok (by
      rw [dsem_app_eq nodes hwf h1, dsem_id_eq nodes h2]
      exact sub_app_id (dsem_closed nodes hwf a' haLt))
  | subAppAppH appId target =>
    simp only [checkStep] at h
    cases h1 : nodes[appId]? with | none => simp [h1] at h | some c1 =>
    rw [h1] at h; cases c1 <;> simp at h
    rename_i f a; cases h2 : nodes[f]? with | none => simp [h2] at h | some c2 =>
    rw [h2] at h; cases c2 <;> simp at h
    rename_i rs; obtain ⟨hch, rfl⟩ := h
    have haLt : a < nodes.size := by
      have hlt := lt_of_getElem?_some h1
      have hw := nodesWf_at hwf h1
      simp only [DCode.wf, Bool.and_eq_true, decide_eq_true_eq] at hw; omega
    exact stateOk_insert_sub hok (by
      rw [dsem_app_eq nodes hwf h1, dsem_appH_eq nodes hwf h2]
      have hrev := checkAppChainAux_sound nodes hwf a rs.reverse target hch
      rw [List.reverse_reverse] at hrev
      exact fun t ht => hrev t (sub_app_appH (dsem_closed nodes hwf a haLt) t ht))
  | subAppLam appId resId =>
    simp only [checkStep] at h
    cases h1 : nodes[appId]? with | none => simp [h1] at h | some c1 =>
    rw [h1] at h; cases c1 <;> simp at h
    rename_i f a; cases h2 : nodes[f]? with | none => simp [h2] at h | some c2 =>
    rw [h2] at h; cases c2 <;> simp at h
    rename_i b env; obtain ⟨⟨hresLt, hci⟩, rfl⟩ := h
    exact stateOk_insert_sub hok (by
      rw [dsem_app_eq nodes hwf h1, dsem_lam_eq nodes hwf h2]
      intro t ⟨u, v, ⟨σ, hσ, hcu⟩, hv, hc⟩
      have h1' : BetaConv t (app (lam (psub (shiftSub σ) b)) v) := hc.trans (hcu.app_congr (.refl v))
      have h2' : BetaConv (app (lam (psub (shiftSub σ) b)) v) (psub (consSub v σ) b) := by
        rw [← subst0_psub_shift]; exact .of_steps (.next .root .refl)
      have hinst := checkInst_sound nodes hwf st.subs hok.1 (a :: env) b resId hci (consSub v σ) (fun i e hi => by
        cases i with
        | zero => simp at hi; subst hi; exact hv
        | succ j =>
          simp only [List.getElem?_cons_succ] at hi
          exact hσ j (dsem nodes e) (by rw [List.getElem?_map, hi]; rfl))
      exact dsem_closed nodes hwf resId hresLt _ _ (h1'.trans h2').symm hinst)
  | subAppLamDrop appId resId =>
    simp only [checkStep] at h
    cases h1 : nodes[appId]? with | none => simp [h1] at h | some c1 =>
    rw [h1] at h; cases c1 <;> simp at h
    rename_i f a; cases h2 : nodes[f]? with | none => simp [h2] at h | some c2 =>
    rw [h2] at h; cases c2 <;> simp at h
    rename_i b env; obtain ⟨⟨⟨hfree, hresLt⟩, hci⟩, rfl⟩ := h
    exact stateOk_insert_sub hok (by
      rw [dsem_app_eq nodes hwf h1, dsem_lam_eq nodes hwf h2]
      intro t ⟨u, v, ⟨σ, hσ, hcu⟩, _, hc⟩
      have h1' : BetaConv t (app (lam (psub (shiftSub σ) b)) v) := hc.trans (hcu.app_congr (.refl v))
      have h2' : BetaConv (app (lam (psub (shiftSub σ) b)) v) (psub σ (dropVar 0 b)) := by
        rw [← psub_cons_dropVar v σ b hfree, ← subst0_psub_shift]; exact .of_steps (.next .root .refl)
      have hinst := checkInst_sound nodes hwf st.subs hok.1 env (dropVar 0 b) resId hci σ
        (fun i e hi => hσ i (dsem nodes e) (by rw [List.getElem?_map, hi]; rfl))
      exact dsem_closed nodes hwf resId hresLt _ _ (h1'.trans h2').symm hinst)
  | subLamConst lamId constId bodyId =>
    simp only [checkStep] at h
    cases h1 : nodes[lamId]? with | none => simp [h1] at h | some c1 =>
    cases h2 : nodes[constId]? with | none => simp [h1, h2] at h | some c2 =>
    rw [h1, h2] at h; cases c1 <;> cases c2 <;> simp at h
    rename_i b env y; obtain ⟨⟨⟨hfree, hci⟩, hsub⟩, rfl⟩ := h
    exact stateOk_insert_sub hok (by
      rw [dsem_lam_eq nodes hwf h1, dsem_const_eq nodes hwf h2]
      intro t ⟨σ, hσ, hc⟩
      have hbody := checkInst_sound nodes hwf st.subs hok.1 env (dropVar 0 b) bodyId hci σ
        (fun i e hi => hσ i (dsem nodes e) (by rw [List.getElem?_map, hi]; rfl))
      have hy := isSub_sound nodes st.subs hok.1 hsub _ hbody
      have heq : psub (shiftSub σ) b = lift 0 (psub σ (dropVar 0 b)) := by
        rw [← psub_lift_zero, lift_dropVar 0 b hfree]
      exact ⟨psub σ (dropVar 0 b), hy, heq ▸ hc⟩)
  | subLamAppH lamId appHId eIds =>
    simp only [checkStep] at h
    cases h1 : nodes[lamId]? with | none => simp [h1] at h | some c1 =>
    cases h2 : nodes[appHId]? with | none => simp [h1, h2] at h | some c2 =>
    rw [h1, h2] at h; cases c1 <;> cases c2 <;> simp at h
    rename_i b env rs
    cases hex : extractHeadAppArgs b with
    | none => simp [hex] at h
    | some es =>
      simp only [hex, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h
      split at h
      · rename_i hcond; cases h
        obtain ⟨⟨⟨hlen1, hlen2⟩, hall1⟩, hall2⟩ := hcond
        obtain ⟨hbEq, hfreeAll⟩ := extractHeadAppArgs_sound hex
        exact stateOk_insert_sub hok (by
          rw [dsem_lam_eq nodes hwf h1, dsem_appH_eq nodes hwf h2]
          intro t ⟨σ, hσ, hc⟩
          have hts : ClsAll (rs.map (dsem nodes)) (es.map fun e => psub σ (dropVar 0 e)) := by
            clear hc hbEq hfreeAll h2 hex
            induction es generalizing eIds rs with
            | nil =>
              cases eIds with
              | nil =>
                cases rs with
                | nil => exact .nil
                | cons _ _ => simp at hlen2
              | cons _ _ => simp at hlen1
            | cons e es' ihe =>
              cases eIds with
              | nil => simp at hlen1
              | cons eid eids' =>
                cases rs with
                | nil => simp at hlen2
                | cons r rs' =>
                  simp only [List.length_cons, Nat.succ.injEq] at hlen1 hlen2
                  simp only [List.map_cons]
                  refine .cons ?_ (ihe (eIds := eids') (rs := rs')
                    (fun p hp => hall2 p (List.mem_cons_of_mem _ hp))
                    (fun p hp => hall1 p (List.mem_cons_of_mem _ hp))
                    hlen1 hlen2)
                  have hc1 := hall1 (e, eid) (List.mem_cons_self ..)
                  have hc2 := hall2 (eid, r) (List.mem_cons_self ..)
                  exact isSub_sound nodes st.subs hok.1 hc2 _
                    (checkInst_sound nodes hwf st.subs hok.1 env (dropVar 0 e) eid hc1 σ
                      (fun i en hi => hσ i (dsem nodes en) (by rw [List.getElem?_map, hi]; rfl)))
          refine ⟨es.map fun e => psub σ (dropVar 0 e), hts, ?_⟩
          have heq : psub (shiftSub σ) b = appList (var 0) ((es.map fun e => psub σ (dropVar 0 e)).map (lift 0)) := by
            rw [hbEq, psub_appList]; simp only [psub, shiftSub, List.map_map]; congr 1
            apply List.map_congr_left; intro e he
            simp only [Function.comp]
            rw [← psub_lift_zero, lift_dropVar 0 e (hfreeAll e he)]
          exact heq ▸ hc)
      · cases h
  | normBase id =>
    simp only [checkStep] at h
    cases h1 : nodes[id]? with | none => simp [h1] at h | some c1 =>
    rw [h1] at h; cases c1 <;> simp at h
    · cases h; exact stateOk_insert_norm hok (by rw [dsem_atom_eq nodes h1]; exact cls_norm_S)
    · cases h; exact stateOk_insert_norm hok (by rw [dsem_id_eq nodes h1]; exact norm_ClsId)
  | normConst id =>
    simp only [checkStep] at h
    cases h1 : nodes[id]? with | none => simp [h1] at h | some c1 =>
    rw [h1] at h; cases c1 <;> simp at h
    rename_i y; obtain ⟨hny, rfl⟩ := h
    exact stateOk_insert_norm hok (by rw [dsem_const_eq nodes hwf h1]; exact norm_ClsConst (hok.2 y hny))
  | normAppH id =>
    simp only [checkStep] at h
    cases h1 : nodes[id]? with | none => simp [h1] at h | some c1 =>
    rw [h1] at h; cases c1 <;> simp at h
    rename_i rs; obtain ⟨hall, rfl⟩ := h
    exact stateOk_insert_norm hok (by
      rw [dsem_appH_eq nodes hwf h1]
      refine norm_ClsAppH fun C hC => ?_
      rw [List.mem_map] at hC; obtain ⟨r, hr, rfl⟩ := hC
      exact hok.2 r (hall r hr))
  | normLam id bodyId =>
    simp only [checkStep] at h
    cases h1 : nodes[id]? with | none => simp [h1] at h | some c1 =>
    rw [h1] at h; cases c1 <;> simp at h
    rename_i b env; obtain ⟨⟨⟨hnb, h0⟩, hci⟩, rfl⟩ := h
    exact stateOk_insert_norm hok (by
      rw [dsem_lam_eq nodes hwf h1]
      intro t ⟨σ, hσ, hc⟩
      have hinst := checkInst_sound nodes hwf st.subs hok.1 (0 :: env) b bodyId hci (consSub (var 0) σ) (fun i e hi => by
        cases i with
        | zero => simp at hi; subst hi; rw [dsem_atom_eq nodes h0]; exact var_in_ClsS 0
        | succ j =>
          simp only [List.getElem?_cons_succ] at hi
          exact hσ j (dsem nodes e) (by rw [List.getElem?_map, hi]; rfl))
      have hnf : HasNormalForm (subst 0 (var 0) (psub (shiftSub σ) b)) := by
        rw [subst0_psub_shift]; exact hok.2 bodyId hnb _ hinst
      obtain ⟨nf, s, hnorm⟩ := (hasNF_subst_var_iff 0 0 (psub (shiftSub σ) b)).mp hnf
      exact hc.hasNormalForm_iff.mpr ⟨lam nf, s.context lam Beta.body, fun ⟨_, st⟩ => by cases st with | body st' => exact hnorm ⟨_, st'⟩⟩)
  | normBySub id target =>
    simp only [checkStep] at h; split at h
    · rename_i hcond; cases h
      simp only [Bool.and_eq_true] at hcond
      exact stateOk_insert_norm hok fun t ht => hok.2 target hcond.2 t (isSub_sound nodes st.subs hok.1 hcond.1 t ht)
    · cases h

def checkSteps (nodes : Array DCode) (steps : List DStep) : Option CheckSt :=
  steps.foldlM (checkStep nodes) {}

theorem checkSteps_sound {nodes : Array DCode} (hwf : nodesWf nodes = true)
    {steps : List DStep} {st : CheckSt} (h : checkSteps nodes steps = some st) :
    StateOk nodes st := by
  unfold checkSteps at h
  suffices ∀ (xs : List DStep) (acc res : CheckSt),
      StateOk nodes acc → xs.foldlM (checkStep nodes) acc = some res → StateOk nodes res from
    this steps {} st ⟨fun _ hc => by simp at hc, fun _ hc => by simp at hc⟩ h
  intro xs; induction xs with
  | nil => intro acc res hok hm; simp at hm; exact hm ▸ hok
  | cons s rest ih =>
    intro acc res hok hm
    simp only [List.foldlM_cons, Option.bind_eq_bind] at hm
    cases hs : checkStep nodes acc s with
    | none => simp [hs] at hm
    | some mid => simp only [hs, Option.bind_some] at hm; exact ih mid res (checkStep_sound hwf hok hs) hm

def verifyDemandCert (t : Term) (nodes : Array DCode) (steps : List DStep) (rootId : Nat) : Bool :=
  if nodesWf nodes then
    match checkSteps nodes steps with
    | some st => checkInst nodes st.subs [] t rootId && st.norms.contains rootId
    | none => false
  else false

theorem verifyDemandCert_sound {t : Term} {nodes : Array DCode} {steps : List DStep} {rootId : Nat}
    (h : verifyDemandCert t nodes steps rootId = true) : HasNormalForm t := by
  unfold verifyDemandCert at h
  split at h
  · rename_i hwf
    cases hcs : checkSteps nodes steps with
    | none => simp [hcs] at h
    | some st =>
      simp only [hcs, Bool.and_eq_true] at h
      have hok := checkSteps_sound hwf hcs
      have hroot := checkInst_sound nodes hwf st.subs hok.1 [] t rootId h.1 Term.var (fun _ _ hi => by cases hi)
      exact hok.2 rootId h.2 t (psub_var_id t ▸ hroot)
  · cases h

-- ============================================================================
-- 2. Untrusted Deterministic Fuel-Bounded Builder (Compute-Then-Check!)
-- ============================================================================

private inductive Task where
  | head (x : Nat) | beta (x : Nat) | betaPost (x hc a : Nat)
  | copy (x v : Nat) | nf (x : Nat) | enter (x : Nat)
  | cConst (x body : Nat) | cAppH (x : Nat) (eIds : List Nat) | done (x : Nat)

private structure BuildSt where
  nodes : Array DCode := #[.atom, .id]
  ids : Std.HashMap DCode Nat := ({} : Std.HashMap DCode Nat).insert .atom 0 |>.insert .id 1
  head : Array (Option Nat) := #[some 0, some 1]
  canon : Array Nat := #[0, 1]
  isDone : Array Bool := #[true, true]
  working : Array UInt8 := #[0, 0]
  steps : Array DStep := #[.normBase 0, .normBase 1]

private def BuildSt.intern (st : BuildSt) (c : DCode) : Nat × BuildSt :=
  match st.ids[c]? with
  | some id => (id, st)
  | none =>
    let id := st.nodes.size
    let h := match c with | .app _ _ => none | _ => some id
    let d := match c with | .atom | .id | .const _ | .appH _ => true | _ => false
    let st1 := { st with
      nodes := st.nodes.push c, ids := st.ids.insert c id,
      head := st.head.push h, canon := st.canon.push id,
      isDone := st.isDone.push d, working := st.working.push 0 }
    let st2 := match c with
      | .const _ => { st1 with steps := st1.steps.push (.normConst id) }
      | .appH _ => { st1 with steps := st1.steps.push (.normAppH id) }
      | _ => st1
    (id, st2)

private def BuildSt.rep (st : BuildSt) (i : Nat) : Nat :=
  match st.head[i]?.join with
  | none => i
  | some j =>
    if !(st.isDone[j]?.getD false) then j
    else match st.nodes[j]? with
      | some DCode.atom | some (DCode.app _ _) => 0
      | _ => st.canon[j]?.getD j

private def BuildSt.ensureRepSub (st : BuildSt) (i : Nat) : Nat × BuildSt :=
  match st.head[i]?.join with
  | none => (i, st)
  | some j =>
    let r := st.rep i
    let st1 := if i != j && j != r then { st with steps := st.steps.push (.subTrans i j r) } else st
    (r, st1)

private def BuildSt.make (st : BuildSt) (env : List Nat) : Term → Nat × BuildSt
  | .var k => st.ensureRepSub (env[k]?.getD 0)
  | .lam b =>
    if b == .var 0 then (1, st)
    else
      let (envRev, st1) := (List.range env.length).foldl (fun (acc, s) k =>
        if hasFreeAt (k + 1) b then
          let (r, s') := s.ensureRepSub (env[k]?.getD 0); (r :: acc, s')
        else (0 :: acc, s)) ([], st)
      st1.intern (.lam b envRev.reverse)
  | .app f a =>
    let (fId, st1) := st.make env f
    let (aId, st2) := st1.make env a
    st2.intern (.app fId aId)

private def BuildSt.buildAppChain (st : BuildSt) (acc : Nat) : List Nat → Nat × BuildSt
  | [] => (acc, st)
  | r :: rs =>
    let (acc', st1) := st.intern (.app acc r)
    st1.buildAppChain acc' rs

private def buildLoop : Nat → List Task → BuildSt → Option BuildSt
  | _, [], st => some st
  | 0, _, _ => none
  | fuel + 1, task :: rest, st =>
    match task with
    | .head x =>
      if (st.head[x]?.join).isSome then buildLoop fuel rest st
      else if ((st.working[x]?.getD 0) &&& 1) != 0 then none
      else
        let st := { st with working := st.working.set! x ((st.working[x]?.getD 0) ||| 1) }
        match st.nodes[x]? with
        | some (DCode.app f _) => buildLoop fuel (.head f :: .beta x :: rest) st
        | _ => buildLoop fuel rest st
    | .beta x =>
      match st.nodes[x]? with
      | some (DCode.app f a) =>
        match st.head[f]?.join with
        | none => none
        | some _ =>
          let (hc, st) := st.ensureRepSub f
          let (appC, st) := if hc == f then (x, st) else
            let (id, s1) := st.intern (.app hc a)
            (id, { s1 with steps := s1.steps.push (.subAppCongr x hc a id) })
          match st.nodes[hc]? with
          | some (DCode.const y) =>
            let hy := st.head[y]?.join
            let st := { st with head := st.head.set! x hy, steps := st.steps.push (.subAppConst appC y) }
            let st := if appC == x then st else { st with steps := st.steps.push (.subTrans x appC y) }
            let st := match hy with
              | some hy' => if hy' == y then st else { st with steps := st.steps.push (.subTrans x y hy') }
              | none => st
            buildLoop fuel rest st
          | some DCode.id =>
            let st := { st with steps := st.steps.push (.subAppId appC a) }
            let st := if appC == x then st else { st with steps := st.steps.push (.subTrans x appC a) }
            buildLoop fuel (.head a :: .copy x a :: rest) st
          | some (DCode.appH _) =>
            buildLoop fuel (.nf a :: .betaPost x hc a :: rest) st
          | some (DCode.lam b env) =>
            if !hasFreeAt 0 b then
              let (v, st) := st.make env (dropVar 0 b)
              let st := { st with steps := st.steps.push (.subAppLamDrop appC v) }
              let st := if appC == x then st else { st with steps := st.steps.push (.subTrans x appC v) }
              buildLoop fuel (.head v :: .copy x v :: rest) st
            else
              buildLoop fuel (.nf a :: .betaPost x hc a :: rest) st
          | some DCode.atom | some (DCode.app _ _) =>
            let st := { st with head := st.head.set! x (some x) }
            buildLoop fuel rest st
          | none => none
      | _ => buildLoop fuel rest st
    | .betaPost x hc a =>
      let (ra, st) := st.ensureRepSub a
      let (fc, st) := st.ensureRepSub hc
      let (appC, st) := match st.nodes[x]? with
        | some (DCode.app f0 a0) =>
          let st := if f0 != hc && hc != fc then { st with steps := st.steps.push (.subTrans f0 hc fc) } else st
          if fc == f0 && ra == a0 then (x, st)
          else
            let (id, s1) := st.intern (.app fc ra)
            (id, { s1 with steps := s1.steps.push (.subAppCongr x fc ra id) })
        | _ => (x, st)
      match st.nodes[fc]? with
      | some (DCode.const y) =>
        let hy := st.head[y]?.join
        let st := { st with head := st.head.set! x hy, steps := st.steps.push (.subAppConst appC y) }
        let st := if appC == x then st else { st with steps := st.steps.push (.subTrans x appC y) }
        let st := match hy with
          | some hy' => if hy' == y then st else { st with steps := st.steps.push (.subTrans x y hy') }
          | none => st
        buildLoop fuel rest st
      | some DCode.id =>
        let st := { st with steps := st.steps.push (.subAppId appC ra) }
        let st := if appC == x then st else { st with steps := st.steps.push (.subTrans x appC ra) }
        buildLoop fuel (.head ra :: .copy x ra :: rest) st
      | some (DCode.appH rs) =>
        let (v, st) := st.buildAppChain ra rs
        let st := { st with steps := st.steps.push (.subAppAppH appC v) }
        let st := if appC == x then st else { st with steps := st.steps.push (.subTrans x appC v) }
        buildLoop fuel (.head v :: .copy x v :: rest) st
      | some (DCode.lam b env) =>
        let (v, st) := st.make (ra :: env) b
        let st := { st with steps := st.steps.push (.subAppLam appC v) }
        let st := if appC == x then st else { st with steps := st.steps.push (.subTrans x appC v) }
        buildLoop fuel (.head v :: .copy x v :: rest) st
      | _ => none
    | .copy x v =>
      let hv := st.head[v]?.join
      let st := { st with head := st.head.set! x hv }
      let st := match hv with
        | some hv' => if hv' == v then st else { st with steps := st.steps.push (.subTrans x v hv') }
        | none => st
      buildLoop fuel rest st
    | .nf x =>
      if st.isDone[x]?.getD false then buildLoop fuel rest st
      else if ((st.working[x]?.getD 0) &&& 2) != 0 then none
      else
        let st := { st with working := st.working.set! x ((st.working[x]?.getD 0) ||| 2) }
        buildLoop fuel (.head x :: .enter x :: .done x :: rest) st
    | .enter x =>
      match st.head[x]?.join with
      | none => none
      | some h =>
        if h != x then buildLoop fuel (.nf h :: rest) st
        else match st.nodes[h]? with
          | some DCode.atom | some DCode.id | some (DCode.const _) | some (DCode.appH _) => buildLoop fuel rest st
          | some (DCode.app f a) => buildLoop fuel (.nf f :: .nf a :: rest) st
          | some (DCode.lam b env) =>
            if !hasFreeAt 0 b then
              let (body, st) := st.make env (dropVar 0 b)
              buildLoop fuel (.nf body :: .cConst x body :: rest) st
            else match extractHeadAppArgs b with
              | some es =>
                let (eIdsRev, st) := es.foldl (fun (acc, s) e =>
                  let (eid, s') := s.make env (dropVar 0 e); (eid :: acc, s')) ([], st)
                let eIds := eIdsRev.reverse
                buildLoop fuel (eIds.map Task.nf ++ (.cAppH x eIds :: rest)) st
              | none =>
                let (body, st) := st.make (0 :: env) b
                buildLoop fuel (.nf body :: rest) st
          | none => none
    | .cConst x body =>
      let (rb, st) := st.ensureRepSub body
      let (cid, st) := st.intern (.const rb)
      let st := { st with
        canon := st.canon.set! x cid,
        steps := st.steps.push (.subLamConst x cid body) |>.push (.normBySub x cid) }
      buildLoop fuel rest st
    | .cAppH x eIds =>
      let (rsRev, st) := eIds.foldl (fun (acc, s) e => let (r, s') := s.ensureRepSub e; (r :: acc, s')) ([], st)
      let (cid, st) := st.intern (.appH rsRev.reverse)
      let st := { st with
        canon := st.canon.set! x cid,
        steps := st.steps.push (.subLamAppH x cid eIds) |>.push (.normBySub x cid) }
      buildLoop fuel rest st
    | .done x =>
      let st := { st with isDone := st.isDone.set! x true }
      let st := match st.head[x]?.join with
        | some h =>
          if h != x then
            let st1 := { st with steps := st.steps.push (.normBySub x h) }
            let r := st1.rep h
            if r != h then { st1 with steps := st1.steps.push (.subTrans x h r) } else st1
          else match st.nodes[h]? with
            | some (DCode.app f _) =>
              let (_, st1) := st.ensureRepSub f
              { st1 with steps := st1.steps.push (.subAppAtom x 0) |>.push (.normBySub x 0) }
            | some (DCode.lam b env) =>
              if st.canon[x]?.getD x != x then st
              else
                let (body, st1) := st.make (0 :: env) b
                { st1 with steps := st1.steps.push (.normLam x body) }
            | _ => st
        | none => st
      buildLoop fuel rest st

-- ============================================================================
-- 3. Public Verifiers (`BDem <bits> <fuel>`) & Soundness Theorems
-- ============================================================================

def verifyBlcDemand (bits : String) (fuel : Nat) : Bool :=
  match Limb.Theory.DecoratedChurch.parseBlc bits with
  | none => false
  | some t =>
    let st0 : BuildSt := {}
    let (rootId, st1) := st0.make [] t
    match buildLoop fuel [.nf rootId] st1 with
    | none => false
    | some stF => verifyDemandCert t stF.nodes stF.steps.toList rootId

theorem verifyBlcDemand_sound {bits : String} {fuel : Nat}
    (h : verifyBlcDemand bits fuel = true) :
    ∃ t, Limb.Theory.DecoratedChurch.parseBlc bits = some t ∧ HasNormalForm t := by
  unfold verifyBlcDemand at h
  cases e : Limb.Theory.DecoratedChurch.parseBlc bits with
  | none => rw [e] at h; contradiction
  | some t =>
    rw [e] at h; dsimp only at h
    cases hb : buildLoop fuel [.nf (BuildSt.make {} [] t).1] (BuildSt.make {} [] t).2 with
    | none => simp [hb] at h
    | some stF => simp only [hb] at h; exact ⟨t, rfl, verifyDemandCert_sound h⟩

def splitBlcDemandArgs : List String → Option (String × Nat)
  | ["BDem", bits, fuelS] => fuelS.toNat?.map (bits, ·)
  | [bits, fuelS] => fuelS.toNat?.map (bits, ·)
  | _ => none

def verifyBlcDemandLine (args : List String) : Bool :=
  match splitBlcDemandArgs args with
  | some (bits, fuel) => verifyBlcDemand bits fuel
  | none => false

theorem verifyBlcDemandLine_sound {args : List String} (h : verifyBlcDemandLine args = true) :
    ∃ bits fuel t, splitBlcDemandArgs args = some (bits, fuel) ∧
      Limb.Theory.DecoratedChurch.parseBlc bits = some t ∧ HasNormalForm t := by
  unfold verifyBlcDemandLine at h
  cases hs : splitBlcDemandArgs args with
  | none => simp [hs] at h
  | some p =>
    rcases p with ⟨bits, fuel⟩; simp only [hs] at h
    obtain ⟨t, ht, hnf⟩ := verifyBlcDemand_sound h
    exact ⟨bits, fuel, t, rfl, ht, hnf⟩

-- ============================================================================
-- 4. Compile-time `#guard` Live Checks on open46#10, #2, #7 + Negative Controls
-- ============================================================================

#guard verifyBlcDemand "0100010110100110100000011100111001011100011010" 10000 == true  -- open46#10
#guard verifyBlcDemand "0100010101101010100000011100111001011100011010" 30000 == true  -- open46#2
#guard verifyBlcDemand "0100010110011010100000011100111001011100011010" 30000 == true  -- open46#7
#guard verifyBlcDemand "010001101000011010" 1000 == false                              -- Omega negative
#guard verifyBlcDemand "010001101000011000010111000000111001111010110" 5000 == false   -- BLC45 div negative
#guard verifyBlcDemandLine ["BDem", "0100010110100110100000011100111001011100011010", "10000"] == true
#guard verifyBlcDemandLine ["BDem", "010001101000011010", "1000"] == false

end Limb.Theory.DemandNorm
