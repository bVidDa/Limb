import Theory.Unitaries

/-!
Counter-Closure Marking Theories (`Tag P` and `Tag G`):
- Part 1 (`Tag P`): 1-Counter Pushdown Safe Marking Automaton over `Fin Q × Nat` (`enc`, `CExpr`, `CRule`, `Rel`, `isSafe`, `unify`, `checkSym`) plus monotone max-depth `RMax`/`evalMax`, `verifyP`/`verifiedP`.
- Part 2 (`Tag G`): Generalized Rate-Guard Evaluator (`Policy := plain | sumGuard | midClamp`, `gDrop`, `GR`, `gSafe`, `evalG`, `verifyG`/`verifiedG`).
- Exposes `verifyCounterTerm` (for `BlcVerify.lean` tag `BC`), `checkLine`, and `audit`.
Zero `sorry`, zero warnings, zero `partial`, standard Lean axioms only.
-/
namespace Limb.Theory.CounterMarks
open Limb.Trap Limb.Trap.Term Limb.Verify Limb.Recurrence Limb.Theory.Schemes
open Limb.Theory.Rates (C C_pos C_inj stripLams stripLams_bad stripExtra)

-- ============================================================================
-- Part 1A: 1-Counter Pushdown Safe Marking Automaton over `Fin Q × Nat`
-- ============================================================================
def enc (Q q k : Nat) : Nat := k * Q + q
theorem enc_inj {Q q1 q2 k1 k2 : Nat} (h1 : q1 < Q) (h2 : q2 < Q) (he : enc Q q1 k1 = enc Q q2 k2) : q1 = q2 ∧ k1 = k2 := by
  unfold enc at he; have hq : Q > 0 := (by omega); have he' : Q * k1 + q1 = Q * k2 + q2 := (by rw [Nat.mul_comm, Nat.mul_comm Q k2]; exact he); have hd := congrArg (· / Q) he'; have hm := congrArg (· % Q) he'
  rw [Nat.mul_add_div hq, Nat.mul_add_div hq, Nat.div_eq_of_lt h1, Nat.div_eq_of_lt h2] at hd; rw [Nat.mul_add_mod, Nat.mul_add_mod, Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hm; exact ⟨hm, by omega⟩
inductive CExpr where | c (n : Nat) | s (n : Nat) deriving DecidableEq
def CExpr.eval (n : Nat) : CExpr → Nat | .c k => k | .s k => n + k
structure CRule where
  qf : Nat
  kf : CExpr
  arg : Option (Nat × CExpr)
  qb : Nat
  kb : CExpr
  deriving DecidableEq
def Rel (Q : Nat) (rules : List CRule) : Rule := fun m a r =>
  ∃ rl ∈ rules, ∃ n, m = enc Q rl.qf (rl.kf.eval n) ∧
    a = rl.arg.map (fun p => enc Q p.1 (p.2.eval n)) ∧ r = enc Q rl.qb (rl.kb.eval n)
def isSafe (Q : Nat) (rules : List CRule) : Bool :=
  decide (2 ≤ Q) &&
  rules.any (fun rl => rl.qf == 1 && rl.kf == .c 0 && rl.arg == some (0, .c 0) && rl.qb == 1 && rl.kb == .c 0) &&
  rules.all fun rl =>
    decide (rl.qf < Q) && decide (rl.qb < Q) &&
    (match rl.arg with | none => true | some (qa, _) => decide (qa < Q)) &&
    if rl.qf == 0 && (rl.kf == .c 0 || rl.kf == .s 0) then
      (rl.qb == 0 && rl.kb == .c 0) || (rl.kf == .s 0 && rl.qb == 0 && rl.kb == .s 0) || (rl.arg == some (1, .c 0))
    else true
theorem safe_Rel {Q rules} (h : isSafe Q rules = true) : Safe (Rel Q rules) := by
  unfold isSafe at h; simp only [Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true, List.all_eq_true] at h
  obtain ⟨⟨hQ, ⟨rl1, hmem1, hrl1⟩⟩, hall⟩ := h; refine ⟨?_, ?_⟩
  · intro a b ⟨rl, hmem, n, hm, ha, hb⟩; have hrl := hall rl hmem
    have he0 : rl.qf = 0 ∧ rl.kf.eval n = 0 := by
      have := enc_inj (Q := Q) (q1 := 0) (k1 := 0) (by omega) hrl.1.1.1 (by rw [enc, Nat.zero_mul, Nat.zero_add]; exact hm); exact ⟨this.1.symm, this.2.symm⟩
    have hcz : (rl.kf == .c 0 || rl.kf == .s 0) = true := by
      cases hk : rl.kf with | c k => simp [hk, CExpr.eval] at he0; rw [he0.2]; rfl | s k => simp [hk, CExpr.eval] at he0; have : k = 0 := (by omega); rw [this]; rfl
    have h0 := hrl.2; simp only [he0.1, hcz, BEq.refl, and_self, ↓reduceIte, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h0
    rcases h0 with (⟨hq0, hkb⟩ | ⟨⟨hkf, hq0⟩, hkb⟩) | harg
    · left; rw [hb, hq0, hkb]; simp [enc, CExpr.eval]
    · left; rw [hb, hq0, hkb]; rw [hkf] at he0; simp [CExpr.eval] at he0; simp [enc, CExpr.eval, he0.2]
    · right; rw [ha, harg]; simp [enc, CExpr.eval]
  · simp only [beq_iff_eq] at hrl1; obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := hrl1; exact ⟨rl1, hmem1, 0, by rw [h1, h2]; simp [enc, CExpr.eval],
      by rw [h3]; simp [enc, CExpr.eval], by rw [h4, h5]; simp [enc, CExpr.eval]⟩
inductive SExpr where | c (n : Nat) | v (id off : Nat) deriving DecidableEq
def SExpr.eval (ρ : Nat → Nat) : SExpr → Nat | .c n => n | .v id off => ρ id + off
def SExpr.lt (nvid : Nat) : SExpr → Prop | .c _ => True | .v id _ => id < nvid
def SExpr.subst (e : SExpr) (vid : Nat) (repl : SExpr) : SExpr := match e with
  | .c n => .c n
  | .v id off => if id == vid then match repl with | .c k => .c (k + off) | .v nid noff => .v nid (noff + off) else .v id off
theorem SExpr.eval_subst (e : SExpr) (vid : Nat) (repl : SExpr) (ρ : Nat → Nat) : (e.subst vid repl).eval ρ = e.eval (fun i => if i = vid then repl.eval ρ else ρ i) := by
  cases e with | c _ => rfl | v id off =>
    simp only [subst]; by_cases h : id = vid
    · subst h; simp only [BEq.refl, ↓reduceIte]; cases repl <;> simp [eval]; omega
    · simp [beq_false_of_ne h, h, eval]
theorem SExpr.subst_lt {e repl : SExpr} {vid lim : Nat} (he : e.lt lim) (hr : repl.lt lim) : (e.subst vid repl).lt lim := by
  cases e with | c _ => trivial | v id off =>
    simp only [subst]; by_cases h : id = vid
    · subst h; simp only [BEq.refl, ↓reduceIte]; cases repl with | c _ => trivial | v _ _ => exact hr
    · simp [beq_false_of_ne h]; exact he
def CExpr.inst (n : SExpr) : CExpr → SExpr | .c k => .c k | .s k => match n with | .c m => .c (m + k) | .v id off => .v id (off + k)
theorem CExpr.eval_inst (ce : CExpr) (n : SExpr) (ρ : Nat → Nat) : (ce.inst n).eval ρ = ce.eval (n.eval ρ) := by
  cases ce with | c _ => rfl | s _ => cases n <;> simp [inst, eval, SExpr.eval]; omega
theorem CExpr.inst_lt {ce : CExpr} {n : SExpr} {lim : Nat} (hn : n.lt lim) : (ce.inst n).lt lim := by
  cases ce with | c _ => trivial | s _ => cases n with | c _ => trivial | v _ _ => exact hn
def unify (kf : CExpr) (sm : SExpr) (nvid : Nat) : Option (SExpr × Option (Nat × SExpr) × Nat) := match kf, sm with
  | .c c1, .c c2 => if c1 == c2 then some (.v nvid 0, none, nvid + 1) else none | .c c1, .v vid c2 => if c2 ≤ c1 then some (.v nvid 0, some (vid, .c (c1 - c2)), nvid + 1) else none | .s c1, .c c2 => if c1 ≤ c2 then some (.c (c2 - c1), none, nvid) else none
  | .s c1, .v vid c2 => if c1 ≤ c2 then some (.v vid (c2 - c1), none, nvid) else some (.v nvid 0, some (vid, .v nvid (c1 - c2)), nvid + 1)
theorem unify_complete (kf : CExpr) (sm : SExpr) (nvid : Nat) (ρ : Nat → Nat) (n : Nat) (hsm : sm.lt nvid) (heq : kf.eval n = sm.eval ρ) : ∃ ne vsub nv, unify kf sm nvid = some (ne, vsub, nv) ∧ nvid ≤ nv ∧ ne.lt nv ∧ (∀ v r, vsub = some (v, r) → r.lt nv) ∧ ∃ ρ', (∀ i, i < nvid → (match vsub with | none => ρ' i | some (v, r) => if i = v then r.eval ρ' else ρ' i) = ρ i) ∧ ne.eval ρ' = n := by
  cases kf with
  | c c1 => cases sm with
    | c c2 =>
      simp only [CExpr.eval, SExpr.eval] at heq
      exact ⟨.v nvid 0, none, nvid + 1, by simp [unify, heq], by omega, Nat.lt_succ_self _, (fun _ _ h => by cases h),
        fun i => if i = nvid then n else ρ i, (fun i hi => by simp [show i ≠ nvid by omega]), by simp [SExpr.eval]⟩
    | v vid c2 =>
      simp only [CExpr.eval, SExpr.eval] at heq
      refine ⟨.v nvid 0, some (vid, .c (c1 - c2)), nvid + 1, by simp [unify, show c2 ≤ c1 by omega], by omega, Nat.lt_succ_self _,
        (fun _ _ h => by cases h; trivial), fun i => if i = nvid then n else ρ i, ?_, by simp [SExpr.eval]⟩
      intro i hi; by_cases hiv : i = vid
      · subst hiv; simp [SExpr.eval]; omega
      · simp [hiv, show i ≠ nvid by omega]
  | s c1 => cases sm with
    | c c2 =>
      simp only [CExpr.eval, SExpr.eval] at heq
      exact ⟨.c (c2 - c1), none, nvid, by simp [unify, show c1 ≤ c2 by omega], Nat.le_refl _, trivial, (fun _ _ h => by cases h), ρ, (fun _ _ => rfl), by simp [SExpr.eval]; omega⟩
    | v vid c2 =>
      simp only [CExpr.eval, SExpr.eval] at heq; by_cases hle : c1 ≤ c2
      · exact ⟨.v vid (c2 - c1), none, nvid, by simp [unify, hle], Nat.le_refl _, hsm, (fun _ _ h => by cases h), ρ, (fun _ _ => rfl), by simp [SExpr.eval]; omega⟩
      · refine ⟨.v nvid 0, some (vid, .v nvid (c1 - c2)), nvid + 1, by simp [unify, hle], by omega, Nat.lt_succ_self _,
          (fun _ _ h => by cases h; exact Nat.lt_succ_self _), fun i => if i = nvid then n else ρ i, ?_, by simp [SExpr.eval]⟩
        intro i hi; by_cases hiv : i = vid
        · subst hiv; simp [SExpr.eval]; omega
        · simp [hiv, show i ≠ nvid by omega]
abbrev PEnv := List (Option (Nat × SExpr))
def PEnv.subst (env : PEnv) (vid : Nat) (repl : SExpr) : PEnv := env.map (Option.map fun p => (p.1, p.2.subst vid repl))
def pEnvVars (env : PEnv) (sm : SExpr) : List Nat :=
  (match sm with | .c _ => [] | .v id _ => [id]) ++ env.filterMap fun o => match o with | some (_, .v id _) => some id | _ => none
def matchRhs (kb : CExpr) (sm : SExpr) (env : PEnv) : List SExpr := match kb with | .c c1 => if sm == .c c1 then [.c 0, .c 1, .c 2] ++ (pEnvVars env sm).map (SExpr.v · 0) else [] | .s c1 => match sm with | .c c2 => if c1 ≤ c2 then [.c (c2 - c1)] else [] | .v id c2 => if c1 ≤ c2 then [.v id (c2 - c1)] else []
def isZeroMark : Nat → SExpr → Bool | 0, .c 0 | 0, .v _ 0 => true | _, _ => false
/-- Bounded `splitVar` (`splitBudget <= 4`) symbolic checker for `Marked (Rel Q rules)`. -/
def checkSym (Q : Nat) (rules : List CRule) : Nat → Nat → PEnv → Term → Nat → SExpr → Nat → Bool
  | 0, _, _, _, _, _, _ => false
  | fuel + 1, sb, env, t, qm, sm, nvid => match t with
    | var i => match env[i]? with | some (some (qv, sv)) => qv == qm && sv == sm | _ => false
    | lam body =>
      if isZeroMark qm sm then false
      else rules.all fun rl =>
        if rl.qf != qm then true
        else match unify rl.kf sm nvid with
          | none => true
          | some (ne, vsub, nv) =>
            let env2 := match vsub with | none => env | some (v, r) => env.subst v r
            checkSym Q rules fuel sb ((rl.arg.map fun p => (p.1, p.2.inst ne)) :: env2) body rl.qb (rl.kb.inst ne) nv
    | app f a =>
      let direct := rules.any fun rl => if rl.qb != qm then false else (matchRhs rl.kb sm env).any fun ne =>
        checkSym Q rules fuel sb env f rl.qf (rl.kf.inst ne) nvid && match rl.arg with | none => true | some (qa, ka) => checkSym Q rules fuel sb env a qa (ka.inst ne) nvid
      if direct then true else match sb with
        | 0 => false
        | sb' + 1 => (pEnvVars env sm).any fun v =>
          checkSym Q rules fuel sb' (env.subst v (.c 0)) (app f a) qm (sm.subst v (.c 0)) nvid &&
          checkSym Q rules fuel sb' (env.subst v (.v v 1)) (app f a) qm (sm.subst v (.v v 1)) nvid
def PEnvMatches (Q : Nat) (env : PEnv) (ρ : Nat → Nat) (Γ : Env) : Prop := ∀ (i q : Nat) (e : SExpr), env[i]? = some (some (q, e)) → Γ i (enc Q q (e.eval ρ))
def PEnvLt (env : PEnv) (nvid : Nat) : Prop := ∀ (i q : Nat) (e : SExpr), env[i]? = some (some (q, e)) → e.lt nvid
theorem pEnvVars_lt {env sm nvid} (he : PEnvLt env nvid) (hs : sm.lt nvid) : ∀ v ∈ pEnvVars env sm, v < nvid := by
  intro v hv; rcases List.mem_append.mp hv with h1 | h2
  · cases sm with | c _ => cases h1 | v _ _ => simp at h1; subst h1; exact hs
  · obtain ⟨o, ho, hm⟩ := List.mem_filterMap.mp h2; cases o with
    | none => cases hm
    | some p => cases p with
      | mk q s => cases s with
        | c _ => cases hm
        | v id off => simp at hm; subst hm; obtain ⟨i, hget⟩ := List.getElem?_of_mem ho; exact he i q (.v id off) hget
theorem pEnvSubst_lt {env : PEnv} {v nvid : Nat} {r : SExpr} (he : PEnvLt env nvid) (hr : r.lt nvid) : PEnvLt (env.subst v r) nvid := by
  intro i q e hi; simp only [PEnv.subst, List.getElem?_map] at hi
  cases hget : env[i]? with | none => simp [hget] at hi | some o => cases o with | none => simp [hget] at hi | some p => simp [hget] at hi; obtain ⟨rfl, rfl⟩ := hi; exact SExpr.subst_lt (he i p.1 p.2 hget) hr
theorem pEnvSubst_matches {Q : Nat} {env : PEnv} {v : Nat} {r : SExpr} {ρ ρ' : Nat → Nat} {Γ : Env} (he : PEnvMatches Q env ρ Γ) (hag : ∀ (i q : Nat) (e : SExpr), env[i]? = some (some (q, e)) → (e.subst v r).eval ρ' = e.eval ρ) : PEnvMatches Q (env.subst v r) ρ' Γ := by
  intro i q e hi; simp only [PEnv.subst, List.getElem?_map] at hi
  cases hget : env[i]? with | none => simp [hget] at hi | some o => cases o with | none => simp [hget] at hi | some p => simp [hget] at hi; obtain ⟨rfl, rfl⟩ := hi; rw [hag i p.1 p.2 hget]; exact he i p.1 p.2 hget
theorem matchRhs_sound {kb sm env ne} (h : ne ∈ matchRhs kb sm env) (ρ : Nat → Nat) : kb.eval (ne.eval ρ) = sm.eval ρ := by
  cases kb with
  | c _ => simp only [matchRhs] at h; split at h; · rename_i heq; simp only [beq_iff_eq] at heq; subst heq; rfl
           · cases h
  | s _ => cases sm with
    | c _ => simp only [matchRhs] at h; split at h; · simp at h; subst h; simp [CExpr.eval, SExpr.eval]; omega
             · cases h
    | v _ _ => simp only [matchRhs] at h; split at h; · simp at h; subst h; simp [CExpr.eval, SExpr.eval]; omega
               · cases h
theorem matchRhs_lt {kb sm env ne nvid} (h : ne ∈ matchRhs kb sm env) (he : PEnvLt env nvid) (hs : sm.lt nvid) : ne.lt nvid := by
  cases kb with
  | c _ => simp only [matchRhs] at h; split at h <;> try (cases h; done)
           rcases List.mem_append.mp h with h1 | h2
           · simp at h1; rcases h1 with rfl | rfl | rfl <;> trivial
           · obtain ⟨v, hv, rfl⟩ := List.mem_map.mp h2; exact pEnvVars_lt he hs v hv
  | s _ => cases sm with
    | c _ => simp only [matchRhs] at h; split at h; · simp at h; subst h; trivial
             · cases h
    | v _ _ => simp only [matchRhs] at h; split at h; · simp at h; subst h; exact hs
               · cases h
theorem checkSym_sound {Q rules} (hsafe : isSafe Q rules = true) : ∀ fuel sb env t qm sm nvid, checkSym Q rules fuel sb env t qm sm nvid = true → qm < Q → PEnvLt env nvid → sm.lt nvid → ∀ ρ Γ, PEnvMatches Q env ρ Γ → Marked (Rel Q rules) Γ t (enc Q qm (sm.eval ρ)) := by
  have hall : ∀ rl ∈ rules, rl.qf < Q ∧ rl.qb < Q ∧ (∀ qa ka, rl.arg = some (qa, ka) → qa < Q) := by
    unfold isSafe at hsafe; simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hsafe; intro rl hmem; have h := hsafe.2 rl hmem; exact ⟨h.1.1.1, h.1.1.2, fun qa ka ha => by rw [ha] at h; exact of_decide_eq_true h.1.2⟩
  intro fuel; induction fuel with
  | zero => intro _ _ _ _ _ _ h; cases h
  | succ fuel ih =>
    intro sb env t qm sm nvid h hqm henvLt hsmLt ρ Γ henv; cases t with
    | var i =>
      simp only [checkSym] at h; cases hi : env[i]? with
      | none => simp [hi] at h
      | some o => cases o with | none => simp [hi] at h | some p => simp only [hi, Bool.and_eq_true, beq_iff_eq] at h; rw [← h.1, ← h.2]; exact .ref (henv i p.1 p.2 hi)
    | lam body =>
      simp only [checkSym] at h; split at h <;> try (cases h; done)
      rename_i hbad
      have hne0 : enc Q qm (sm.eval ρ) ≠ 0 := fun hz => by
        have h0 := enc_inj (Q := Q) hqm (by omega) (show enc Q qm (sm.eval ρ) = enc Q 0 0 by rw [hz]; simp [enc])
        apply hbad; rw [h0.1]; cases sm with | c _ => simp [SExpr.eval] at h0; rw [h0.2]; rfl | v _ k => simp [SExpr.eval] at h0; have : k = 0 := (by omega); rw [this]; rfl
      apply Marked.abs hne0; intro a b ⟨rl, hmem, n, hm, ha, hb⟩; have hrlB := hall rl hmem; have ⟨hqe, hke⟩ := enc_inj hqm hrlB.1 hm; have hrule := List.all_eq_true.mp h rl hmem
      simp only [show (rl.qf != qm) = false by simp [hqe], Bool.false_eq_true, ↓reduceIte] at hrule; obtain ⟨ne, vsub, nv, hun, hnv, hneLt, hvsubLt, ρ', hρ', hneEval⟩ := unify_complete rl.kf sm nvid ρ n hsmLt hke.symm; simp only [hun] at hrule
      have hbody := ih sb _ body rl.qb (rl.kb.inst ne) nv hrule hrlB.2.1
        (fun i q e hi => by cases i with
          | zero => cases harg : rl.arg with | none => simp [harg] at hi | some p => simp [harg] at hi; obtain ⟨rfl, rfl⟩ := hi; exact CExpr.inst_lt hneLt
          | succ i => cases hv : vsub with
            | none => simp [hv] at hi; exact (match e, henvLt i q e hi with | .c _, _ => trivial | .v _ _, h => Nat.lt_of_lt_of_le h hnv)
            | some vr => simp only [hv] at hi; exact pEnvSubst_lt (fun j q' e' hj => match e', henvLt j q' e' hj with | .c _, _ => trivial | .v _ _, h => Nat.lt_of_lt_of_le h hnv) (hvsubLt vr.1 vr.2 hv) i q e hi)
        (CExpr.inst_lt hneLt) ρ' (push Γ a)
        (fun i q e hi => by cases i with
          | zero => cases harg : rl.arg with | none => simp [harg] at hi | some p => simp [harg] at hi; obtain ⟨rfl, rfl⟩ := hi; rw [ha, harg]; simp [push, CExpr.eval_inst, hneEval]
          | succ i => rw [push]; cases hv : vsub with
            | none => simp only [hv] at hi; have := henv i q e hi; cases e with | c _ => exact this | v id _ => have heq := hρ' id (henvLt i q _ hi); simp only [hv] at heq; simpa [SExpr.eval, heq] using this
            | some vr => simp only [hv] at hi; exact pEnvSubst_matches henv (fun j q' e' hj => by rw [SExpr.eval_subst]; cases e' with | c _ => rfl | v id off => have heq := hρ' id (henvLt j q' _ hj); simp only [hv] at heq; show (if id = vr.1 then vr.2.eval ρ' else ρ' id) + off = ρ id + off; rw [heq]) i q e hi)
      rwa [hb, ← hneEval, ← CExpr.eval_inst]
    | app f a =>
      simp only [checkSym] at h; split at h
      · rename_i hdir; obtain ⟨rl, hmem, hrl⟩ := List.any_eq_true.mp hdir; have hrlB := hall rl hmem
        split at hrl <;> try (cases hrl; done)
        rename_i hqb; have hqbEq : rl.qb = qm := by simpa using hqb
        obtain ⟨ne, hneMem, hboth⟩ := List.any_eq_true.mp hrl; simp only [Bool.and_eq_true] at hboth; have hneLt := matchRhs_lt hneMem henvLt hsmLt; have hmf := ih sb env f rl.qf (rl.kf.inst ne) nvid hboth.1 hrlB.1 henvLt (CExpr.inst_lt hneLt) ρ Γ henv
        rw [CExpr.eval_inst] at hmf
        refine .ap hmf ⟨rl, hmem, ne.eval ρ, rfl, rfl, by rw [hqbEq, matchRhs_sound hneMem ρ]⟩ fun m hm => ?_
        cases harg : rl.arg with | none => simp [harg] at hm | some p =>
          simp only [harg, Option.map_some, Option.some.injEq] at hm; subst hm; have haCheck := hboth.2; simp only [harg] at haCheck
          simpa [CExpr.eval_inst] using ih sb env a p.1 (p.2.inst ne) nvid haCheck (hrlB.2.2 p.1 p.2 harg) henvLt (CExpr.inst_lt hneLt) ρ Γ henv
      · cases sb with
        | zero => cases h
        | succ sb' =>
          obtain ⟨v, hvMem, hsplit⟩ := List.any_eq_true.mp h; simp only [Bool.and_eq_true] at hsplit
          have hvLt : v < nvid := pEnvVars_lt henvLt hsmLt v hvMem
          by_cases hv0 : ρ v = 0
          · have hsubEq : ∀ e : SExpr, (e.subst v (.c 0)).eval ρ = e.eval ρ := fun e => by
              rw [SExpr.eval_subst]; cases e with | c _ => rfl | v id _ => by_cases h : id = v <;> simp [h, hv0, SExpr.eval]
            have hres := ih sb' (env.subst v (.c 0)) (app f a) qm (sm.subst v (.c 0)) nvid hsplit.1 hqm (pEnvSubst_lt henvLt trivial) (SExpr.subst_lt hsmLt trivial) ρ Γ (pEnvSubst_matches henv fun _ _ e _ => hsubEq e)
            rwa [hsubEq sm] at hres
          · let ρ1 : Nat → Nat := fun j => if j = v then ρ v - 1 else ρ j
            have hsubEq : ∀ e : SExpr, (e.subst v (.v v 1)).eval ρ1 = e.eval ρ := fun e => by
              rw [SExpr.eval_subst]; cases e with | c _ => rfl | v id _ =>
                by_cases h : id = v
                · subst h; simp [ρ1, SExpr.eval]; omega
                · simp [ρ1, h, SExpr.eval]
            have hres := ih sb' (env.subst v (.v v 1)) (app f a) qm (sm.subst v (.v v 1)) nvid hsplit.2 hqm (pEnvSubst_lt henvLt hvLt) (SExpr.subst_lt hsmLt hvLt) ρ1 Γ (pEnvSubst_matches henv fun _ _ e _ => hsubEq e)
            rwa [hsubEq sm] at hres

-- ============================================================================
-- Part 1B: Preorder-Subsumed Safe Marking & Monotone Max-Depth (`RMax`)
-- ============================================================================
structure PreSafe (R : Rule) (P : Nat → Nat → Prop) : Prop where
  refl : ∀ m, P m m
  zero_l : ∀ m, P m 0 → m = 0
  zero_r : ∀ m, P 0 m → m = 0
  one_r : ∀ m, P m 1 → m = 1
  compat : ∀ m1 m2 a b, P m1 m2 → R m2 a b → ∃ a' b', R m1 a' b' ∧ (∀ x, a' = some x → ∃ y, a = some y ∧ P y x) ∧ P b' b
inductive MarkedS (R : Rule) (P : Nat → Nat → Prop) : Env → Term → Nat → Prop where
  | ref : Γ i m → MarkedS R P Γ (var i) m
  | ap  : MarkedS R P Γ f m → R m a r → (∀ j, a = some j → MarkedS R P Γ x j) → MarkedS R P Γ (app f x) r
  | abs : m ≠ 0 → (∀ a b, R m a b → MarkedS R P (push Γ a) t b) → MarkedS R P Γ (lam t) m
  | sub : MarkedS R P Γ t m1 → P m1 m2 → MarkedS R P Γ t m2
theorem MarkedS.up {R P Γ t m} (h : MarkedS R P Γ t m) : ∀ {Δ c}, (∀ i j, Γ i j → Δ (if i < c then i else i + 1) j) → MarkedS R P Δ (lift c t) m := by
  induction h with
  | ref h => intro _ _ sub; exact .ref (sub _ _ h) | ap _ r _ ihf iha => intro _ _ sub; exact .ap (ihf sub) r (fun j hj => iha j hj sub)
  | abs nz _ ih => intro Δ c sub; exact .abs nz fun a b r => ih a b r fun i j h => by cases i with | zero => exact h | succ i => have hs := sub i j h; by_cases hlt : i < c <;> simp [push, hlt, Nat.succ_lt_succ_iff] at hs ⊢ <;> exact hs
  | sub _ hp ih => intro _ _ sub; exact .sub (ih sub) hp
theorem MarkedS.subT {R P} {Γ t m} (h : MarkedS R P Γ t m) : ∀ {Δ d s}, (∀ j, Γ d j → MarkedS R P Δ s j) → (∀ i j, i < d → Γ i j → Δ i j) → (∀ i j, d < i → Γ i j → Δ (i - 1) j) → MarkedS R P Δ (subst d s t) m := by
  induction h with
  | ref h => intro _ _ _ hs lo hi; simp only [subst]; split; exact .ref (lo _ _ ‹_› h); split; subst ‹_›; exact hs _ h; exact .ref (hi _ _ (by omega) h)
  | ap _ r _ ihf iha => intro _ _ _ hs lo hi; exact .ap (ihf hs lo hi) r (fun j hj => iha j hj hs lo hi)
  | abs nz _ ih => intro _ _ _ hs lo hi; exact .abs nz fun a b r => ih a b r (fun j h => (hs j h).up fun _ _ hk => hk) (fun i j lt h => by cases i with | zero => exact h | succ i => exact lo i j (Nat.lt_of_succ_lt_succ lt) h) (fun i j gt h => by cases i with | zero => omega | succ i => cases i with | zero => omega | succ i' => exact hi (i' + 1) j (Nat.lt_of_succ_lt_succ gt) h)
  | sub _ hp ih => intro _ _ _ hs lo hi; exact .sub (ih hs lo hi) hp
theorem MarkedS.invAbs {R P} (hP : PreSafe R P) {Γ t m} (h : MarkedS R P Γ (lam t) m) : m ≠ 0 ∧ ∀ a b, R m a b → MarkedS R P (push Γ a) t b := by
  have hweak : ∀ {Δ1 Δ2 u k}, MarkedS R P Δ1 u k → (∀ i x, Δ1 i x → ∃ y, Δ2 i y ∧ P y x) → MarkedS R P Δ2 u k := by
    intro Δ1 Δ2 u k hm hsub; induction hm generalizing Δ2 with
    | ref hx => obtain ⟨y, hy, hpy⟩ := hsub _ _ hx; exact .sub (.ref hy) hpy | ap _ r _ ihf iha => exact .ap (ihf hsub) r (fun j hj => iha j hj hsub)
    | abs nz _ ih => exact .abs nz fun c d hr => ih c d hr fun i x hx => by cases i with | zero => exact ⟨x, hx, hP.refl x⟩ | succ i => exact hsub i x hx
    | sub _ hp' ih => exact .sub (ih hsub) hp'
  generalize he : lam t = u at h; induction h with
  | ref | ap => cases he | abs nz body => cases he; exact ⟨nz, body⟩
  | sub _ hp ih =>
    obtain ⟨nz1, body1⟩ := ih he; refine ⟨fun h0 => nz1 (hP.zero_l _ (h0 ▸ hp)), fun a b hr => ?_⟩
    obtain ⟨a', b', hr', harg, hpb⟩ := hP.compat _ _ a b hp hr
    exact .sub (hweak (body1 a' b' hr') fun i x hx => by cases i with | zero => exact harg x hx | succ i => exact ⟨x, hx, hP.refl x⟩) hpb
theorem MarkedS.beta {R P} (hP : PreSafe R P) {Γ t u m} (b : Beta t u) (h : MarkedS R P Γ t m) : MarkedS R P Γ u m := by
  induction b generalizing Γ m with
  | root => generalize he : app (lam _) _ = w at h; induction h with | ref | abs => cases he | sub _ hp ih => exact .sub (ih he) hp | ap hf hr ha => cases he; exact ((hf.invAbs hP).2 _ _ hr).subT ha (fun _ _ lt => nomatch lt) (fun i _ gt h => by cases i with | zero => omega | succ i => exact h)
  | body _ ih => obtain ⟨nz, body⟩ := h.invAbs hP; exact .abs nz (fun a b r => ih (body a b r))
  | left _ ih => generalize he : app _ _ = w at h; induction h with | ref | abs => cases he | sub _ hp ihs => exact .sub (ihs he) hp | ap hf hr ha => cases he; exact .ap (ih hf) hr ha
  | right _ ih => generalize he : app _ _ = w at h; induction h with | ref | abs => cases he | sub _ hp ihs => exact .sub (ihs he) hp | ap hf hr ha => cases he; exact .ap hf hr (fun j hj => ih (ha j hj))
theorem MarkedS.steps {R P} (hP : PreSafe R P) (p : Steps t u) (h : MarkedS R P Γ t m) : MarkedS R P Γ u m := by induction p with | refl => exact h | next b _ ih => exact ih (h.beta hP b)
theorem MarkedS.normal {R P} (hS : Safe R) (hP : PreSafe R P) {Γ t b} (h : MarkedS R P Γ t b) (env : Ordinary Γ) (nf : Normal t) : b = 0 ∨ ((∃ M, t = lam M) ∧ b ≠ 1) := by
  induction h with
  | ref hi => exact .inl (env _ _ hi)
  | ap _ r _ il ir =>
    rcases il env (by rintro ⟨_, p⟩; exact nf ⟨_, .left p⟩) with eq | ⟨⟨_, eq⟩, _⟩
    · rw [eq] at r; rcases hS.zero _ _ r with z | one; exact .inl z; rcases ir 1 one env (by rintro ⟨_, p⟩; exact nf ⟨_, .right p⟩) with bad | ⟨_, bad⟩; contradiction; exact False.elim (bad rfl)
    · rw [eq] at nf; exact False.elim (nf ⟨_, .root⟩)
  | abs _ _ ih => refine .inr ⟨⟨_, rfl⟩, fun eq => ?_⟩; rw [eq] at ih; rcases ih _ _ hS.one env.under (by rintro ⟨_, p⟩; exact nf ⟨_, .body p⟩) with bad | ⟨_, bad⟩; contradiction; exact bad rfl
  | sub _ hp ih => rcases ih env nf with eq | ⟨hl, hne⟩; exact .inl (hP.zero_r _ (eq ▸ hp)); exact .inr ⟨hl, fun h1 => hne (hP.one_r _ (h1 ▸ hp))⟩
theorem noNormalFormS {R P} (hS : Safe R) (hP : PreSafe R P) {t} (h : MarkedS R P initial t 1) : ¬ HasNormalForm t := by
  rintro ⟨u, p, nf⟩; rcases (h.steps hP p).normal hS hP (fun _ _ h => h) nf with bad | ⟨_, bad⟩; contradiction; exact bad rfl
def DM (k : Nat) : Nat := k + 2
def PreMax (m1 m2 : Nat) : Prop := m1 = m2 ∨ (m1 = 1 ∧ m2 ≠ 0) ∨ ∃ a b, a ≤ b ∧ m1 = DM a ∧ m2 = DM b
inductive RMax : Rule where
  | base : RMax 1 (some 0) 1 | absorb : RMax 1 none 1 | bang : RMax (DM 0) (some (DM 0)) 1
  | step : 0 < a + b → RMax (DM a) (some (DM b)) (DM (max a b - 1))
theorem safe_RMax : Safe RMax where
  one := .base
  zero := by intro a b h; generalize he : (0 : Nat) = z at h; cases h with | bang | step _ => unfold DM at he; omega | _ => contradiction
theorem preSafe_RMax : PreSafe RMax PreMax where
  refl _ := Or.inl rfl
  zero_l := fun _ h => by rcases h with rfl | ⟨_, h0⟩ | ⟨_, _, _, _, h0⟩; rfl; exact absurd rfl h0; unfold DM at h0; omega
  zero_r := fun _ h => by rcases h with rfl | ⟨h1, _⟩ | ⟨_, _, _, h0, _⟩; rfl; omega; unfold DM at h0; omega
  one_r := fun _ h => by rcases h with rfl | ⟨rfl, _⟩ | ⟨_, _, _, _, h1⟩; rfl; rfl; unfold DM at h1; omega
  compat := fun m1 m2 a b hle hr => by
    rcases hle with rfl | ⟨rfl, _⟩ | ⟨a1, a2, h12, rfl, rfl⟩
    · exact ⟨a, b, hr, (fun x hx => ⟨x, hx, Or.inl rfl⟩), Or.inl rfl⟩
    · have hb0 : b ≠ 0 := by cases hr with | base => omega | absorb => omega | bang => omega | step _ => unfold DM; omega
      exact ⟨none, 1, .absorb, (fun _ hx => by cases hx), Or.inr (Or.inl ⟨rfl, hb0⟩)⟩
    · generalize he : DM a2 = z at hr; cases hr with | base => unfold DM at he; omega | absorb => unfold DM at he; omega | bang => unfold DM at he; have ha1 : a1 = 0 := (by omega); subst ha1; exact ⟨some (DM 0), 1, .bang, (fun x hx => ⟨x, hx, Or.inl rfl⟩), Or.inl rfl⟩ | @step a2' c hpos =>
        unfold DM at he; have ha2 : a2' = a2 := (by omega); subst ha2
        by_cases hz : a1 = 0 ∧ c = 0
        · rw [hz.1, hz.2]; exact ⟨some (DM 0), 1, .bang, (fun x hx => ⟨x, hx, Or.inl rfl⟩), Or.inr (Or.inl ⟨rfl, by unfold DM; omega⟩)⟩
        · exact ⟨some (DM c), DM (max a1 c - 1), .step (by omega), (fun x hx => ⟨x, hx, Or.inl rfl⟩), Or.inr (Or.inr ⟨max a1 c - 1, max a2' c - 1, by omega, rfl, rfl⟩)⟩
inductive MAtom where | c (n : Nat) | v (id plus minus : Nat) deriving DecidableEq
def MAtom.eval (ρ : Nat → Nat) : MAtom → Nat | .c n => n | .v id p m => ρ id + p - m
def MAtom.dec : MAtom → MAtom | .c n => .c (n - 1) | .v id p m => .v id p (m + 1)
def MAtom.inc : MAtom → MAtom | .c n => .c (n + 1) | .v id p 0 => .v id (p + 1) 0 | .v id p (m + 1) => .v id p m
def MAtom.isPos : MAtom → Bool | .c n => decide (0 < n) | .v _ p m => decide (m < p)
def MAtom.le : MAtom → MAtom → Bool
  | .c n1, .c n2 => decide (n1 ≤ n2) | .c 0, .v _ _ _ => true | .c n1, .v _ p2 m2 => decide (n1 + m2 ≤ p2) | .v i1 p1 m1, .v i2 p2 m2 => i1 == i2 && decide (p1 + m2 ≤ p2 + m1) | _, _ => false
theorem MAtom.le_sound {a b : MAtom} (h : a.le b = true) (ρ : Nat → Nat) : a.eval ρ ≤ b.eval ρ := by
  cases a with
  | c n1 => cases b with | c _ => simp [le, eval] at h ⊢; omega | v _ _ _ => cases n1 with | zero => simp [eval] | succ _ => simp [le, eval] at h ⊢; omega
  | v _ _ _ => cases b with | c _ => cases h | v _ _ _ => simp only [le, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h; rw [h.1]; simp [eval]; omega
inductive MVal where | div | m (atoms : List MAtom) deriving DecidableEq
def mMax (ρ : Nat → Nat) : List MAtom → Nat | [] => 0 | a :: as => max (a.eval ρ) (mMax ρ as)
def MVal.mark (ρ : Nat → Nat) : MVal → Nat | .div => 1 | .m as => DM (mMax ρ as)
def mLe (xs ys : List MAtom) : Bool := xs.all fun x => ys.any fun y => x.le y
def MVal.le : MVal → MVal → Bool | .div, _ => true | .m xs, .m ys => mLe xs ys | _, .div => false
def mValVars : MVal → List Nat | .div => [] | .m as => as.filterMap fun a => match a with | .v id _ _ => some id | _ => none
theorem mMax_append (ρ xs ys) : mMax ρ (xs ++ ys) = max (mMax ρ xs) (mMax ρ ys) := by induction xs with | nil => simp [mMax] | cons _ _ ih => simp [mMax, ih, Nat.max_assoc]
theorem mMax_dec (ρ xs) : mMax ρ (xs.map MAtom.dec) = mMax ρ xs - 1 := by
  induction xs with | nil => rfl | cons x _ ih =>
    simp only [List.map_cons, mMax, ih]
    have : x.dec.eval ρ = x.eval ρ - 1 := by cases x with | c _ => rfl | v _ _ _ => simp [MAtom.dec, MAtom.eval]; omega
    rw [this]; omega
theorem mMax_pos {xs} (h : xs.any MAtom.isPos = true) (ρ) : 0 < mMax ρ xs := by
  induction xs with
  | nil => cases h
  | cons x _ ih =>
    simp only [List.any_cons, Bool.or_eq_true] at h; simp only [mMax]
    rcases h with hx | hxs
    · have : 0 < x.eval ρ := by cases x <;> simp [MAtom.isPos, MAtom.eval] at hx ⊢ <;> omega
      omega
    · have := ih hxs; omega
theorem mMax_zero {as} (h : as.all (fun a => a == .c 0) = true) (ρ) : mMax ρ as = 0 := by
  induction as with | nil => rfl | cons _ _ ih => simp only [List.all_cons, Bool.and_eq_true, beq_iff_eq] at h; rw [mMax, h.1, ih h.2]; rfl
theorem mLe_sound {xs ys} (h : mLe xs ys = true) (ρ) : mMax ρ xs ≤ mMax ρ ys := by
  induction xs with | nil => exact Nat.zero_le _ | cons x _ ih =>
    simp only [mLe, List.all_cons, Bool.and_eq_true] at h
    have hx : x.eval ρ ≤ mMax ρ ys := by
      have h1 := h.1; clear h ih; induction ys with
      | nil => cases h1
      | cons y _ ihy =>
        simp only [List.any_cons, Bool.or_eq_true] at h1; simp only [mMax]
        rcases h1 with hxy | hys
        · have := MAtom.le_sound hxy ρ; omega
        · have := ihy hys; omega
    have hxs := ih h.2; simp only [mMax]; omega
theorem MVal.le_sound {v1 v2 : MVal} (h : v1.le v2 = true) (ρ : Nat → Nat) : PreMax (v1.mark ρ) (v2.mark ρ) := by
  cases v1 with
  | div => cases v2 with | div => exact Or.inl rfl | m _ => exact Or.inr (Or.inl ⟨rfl, by simp [mark, DM]⟩)
  | m _ => cases v2 with | div => cases h | m _ => exact Or.inr (Or.inr ⟨_, _, mLe_sound h ρ, rfl, rfl⟩)
theorem mMax_agree (ρ1 ρ2 : Nat → Nat) (as : List MAtom) (h : ∀ x ∈ mValVars (.m as), ρ1 x = ρ2 x) : mMax ρ1 as = mMax ρ2 as := by
  induction as with | nil => rfl | cons a as ih =>
    simp only [mMax]; have ha : a.eval ρ1 = a.eval ρ2 := by cases a with | c _ => rfl | v id _ _ => simp [MAtom.eval, h id (by simp [mValVars])]
    rw [ha, ih fun x hx => h x (by unfold mValVars at hx ⊢; simp only [List.filterMap_cons]; split; exact hx; exact List.mem_cons_of_mem _ hx)]
def mValAtoms : MVal → List MAtom | .div => [.c 0] | .m ys => ys
def incAtoms (xs : List MAtom) : List MAtom := if xs.isEmpty then [.c 1] else xs.map MAtom.inc
mutual
def evalMax : Nat → List (Option MVal) → Term → Option MVal → Nat → Option MVal
  | 0, _, _, _, _ => none
  | fuel + 1, env, t, tgt, nvid =>
    let fin (v : MVal) : Option MVal := match tgt with | none => some v | some u => if v.le u then some u else none
    match t with
    | var i => match env[i]? with | some (some v) => fin v | _ => none
    | lam body => match tgt with
      | some .div => none
      | some (.m ts) => if checkLamMax fuel env body nvid ts then some (.m ts) else none
      | none =>
        let tryC := if checkLamMax fuel env body nvid [.c 0] then some (.m [.c 0]) else if checkLamMax fuel env body nvid [.c 1] then some (.m [.c 1]) else if checkLamMax fuel env body nvid [.c 2] then some (.m [.c 2]) else none
        match evalMax fuel (none :: env) body none nvid with | some (.m xs) => let ts := incAtoms xs; if checkLamMax fuel env body nvid ts then some (.m ts) else tryC | _ => tryC
    | app f a => match evalMax fuel env f none nvid with
      | some .div => fin .div | none => none
      | some (.m xs) => match evalMax fuel env a none nvid with
        | none => none
        | some va =>
          let ys := mValAtoms va
          if (xs ++ ys).all (· == .c 0) then fin .div else if (xs ++ ys).any MAtom.isPos then fin (.m ((xs ++ ys).map MAtom.dec)) else none
def checkLamMax (fuel : Nat) (env : List (Option MVal)) (body : Term) (nvid : Nat) (ts : List MAtom) : Bool :=
  (if ts.any MAtom.isPos then (evalMax fuel (some (.m [.c 0]) :: env) body (some (.m (ts.map MAtom.dec))) nvid).isSome else if ts.all (· == .c 0) then (evalMax fuel (some (.m [.c 0]) :: env) body (some .div) nvid).isSome else false) &&
  (evalMax fuel (some (.m [.c 1]) :: env) body (some (.m ((ts ++ [MAtom.c 1]).map MAtom.dec))) nvid).isSome &&
  (evalMax fuel (some (.m [.v nvid 2 0]) :: env) body (some (.m ((ts ++ [MAtom.v nvid 2 0]).map MAtom.dec))) (nvid + 1)).isSome
end
def MEnvMatches (env : List (Option MVal)) (ρ : Nat → Nat) (Γ : Env) : Prop := ∀ (i : Nat) (v : MVal), env[i]? = some (some v) → Γ i (v.mark ρ)
def MEnvLt (env : List (Option MVal)) (nvid : Nat) : Prop := ∀ (i : Nat) (v : MVal), env[i]? = some (some v) → ∀ x ∈ mValVars v, x < nvid
theorem mValVars_map {f : MAtom → MAtom} {nvid : Nat} (hf : ∀ a x, (match f a with | .v id _ _ => id = x | .c _ => False) → match a with | .v id _ _ => id = x | .c _ => False) {v : MVal} (hv : ∀ x ∈ mValVars v, x < nvid) : ∀ x ∈ mValVars (match v with | .div => .div | .m as => .m (as.map f)), x < nvid := by
  intro x hx; cases v with | div => cases hx | m as =>
    simp only [mValVars, List.mem_filterMap, List.mem_map] at hx; obtain ⟨_, ⟨a, ha, rfl⟩, hfa⟩ := hx
    have hx' : match f a with | .v id _ _ => id = x | .c _ => False := by cases hf' : f a with | c _ => simp [hf'] at hfa | v _ _ _ => simp [hf'] at hfa; exact hfa
    have ha' := hf a x hx'; cases a with | c _ => cases ha' | v id p m => subst ha'; exact hv id (by unfold mValVars; exact List.mem_filterMap.mpr ⟨.v id p m, ha, rfl⟩)
theorem evalMax_sound : ∀ fuel env t tgt nvid res, evalMax fuel env t tgt nvid = some res → MEnvLt env nvid → (∀ u, tgt = some u → ∀ x ∈ mValVars u, x < nvid) → (∀ u, tgt = some u → res = u) ∧ (∀ x ∈ mValVars res, x < nvid) ∧ (∀ ρ Γ, MEnvMatches env ρ Γ → MarkedS RMax PreMax Γ t (res.mark ρ)) := by
  intro fuel; induction fuel with | zero => intro _ _ _ _ _ h; simp [evalMax] at h | succ fuel ih =>
  intro env t tgt nvid res h henvLt htgtLt
  have hfin : ∀ {tgt' : Option MVal} {v : MVal}, (∀ u, tgt' = some u → ∀ x ∈ mValVars u, x < nvid) →
      (match tgt' with | none => some v | some u => if v.le u then some u else none) = some res →
      (∀ x ∈ mValVars v, x < nvid) → (∀ ρ Γ, MEnvMatches env ρ Γ → MarkedS RMax PreMax Γ t (v.mark ρ)) →
      (∀ u, tgt' = some u → res = u) ∧ (∀ x ∈ mValVars res, x < nvid) ∧ (∀ ρ Γ, MEnvMatches env ρ Γ → MarkedS RMax PreMax Γ t (res.mark ρ)) := by
    intro tgt' v ht' hmf hvLt hvm; cases tgt' with
    | none => cases hmf; exact ⟨(fun _ h => by cases h), hvLt, hvm⟩
    | some u =>
      simp only at hmf; split at hmf <;> try (cases hmf; done)
      rename_i hle; cases Option.some.inj hmf; exact ⟨(fun _ h => Option.some.inj h), ht' res rfl, fun ρ Γ hΓ => .sub (hvm ρ Γ hΓ) (MVal.le_sound hle ρ)⟩
  have hdecLt : ∀ (as : List MAtom) (lim : Nat), (∀ x ∈ mValVars (.m as), x < lim) → ∀ x ∈ mValVars (.m (as.map MAtom.dec)), x < lim := fun as lim has =>
    mValVars_map (v := .m as) (fun a x h => by cases a with | c _ => cases h | v _ _ _ => exact h) has
  have hlam : ∀ {body ts}, (∀ x ∈ mValVars (.m ts), x < nvid) → checkLamMax fuel env body nvid ts = true →
      ∀ ρ Γ, MEnvMatches env ρ Γ → MarkedS RMax PreMax Γ (lam body) (MVal.mark ρ (.m ts)) := by
    intro body ts htsLt hchk ρ Γ henv; unfold checkLamMax at hchk; simp only [Bool.and_eq_true] at hchk; obtain ⟨⟨hok0, hok1⟩, hok2⟩ := hchk; apply MarkedS.abs (by simp [MVal.mark, DM]); intro a b hr; generalize he : MVal.mark ρ (.m ts) = z at hr
    cases hr with
    | base => simp [MVal.mark, DM] at he | absorb => simp [MVal.mark, DM] at he
    | bang =>
      simp [MVal.mark, DM] at he
      have hnp : ts.any MAtom.isPos = false := by cases hp : ts.any MAtom.isPos with | false => rfl | true => have := mMax_pos hp ρ; omega
      simp only [hnp, Bool.false_eq_true, ↓reduceIte] at hok0; split at hok0 <;> try (cases hok0; done)
      obtain ⟨r0, hr0⟩ := Option.isSome_iff_exists.mp hok0
      have ⟨hr0eq, _, hr0m⟩ := ih _ body (some .div) nvid r0 hr0 (fun i v hi => by cases i with | zero => cases hi; intro _ hx; cases hx | succ i => exact henvLt i v hi) (fun _ hu => by cases hu; intro _ hx; cases hx)
      rw [hr0eq .div rfl] at hr0m; exact hr0m ρ (push Γ (some (DM 0))) (fun i v hi => by cases i with | zero => cases hi; rfl | succ i => exact henv i v hi)
    | @step a' c hpos =>
      simp [MVal.mark, DM] at he; subst he
      cases c with
      | zero =>
        have htp : ts.any MAtom.isPos = true := by
          cases hp : ts.any MAtom.isPos with | true => rfl | false =>
            simp only [hp, Bool.false_eq_true, ↓reduceIte] at hok0; split at hok0 <;> try (cases hok0; done)
            have := mMax_zero ‹_› ρ; omega
        simp only [htp, ↓reduceIte] at hok0; obtain ⟨r0, hr0⟩ := Option.isSome_iff_exists.mp hok0; have ⟨hr0eq, _, hr0m⟩ := ih _ body (some (.m (ts.map MAtom.dec))) nvid r0 hr0
          (fun i v hi => by cases i with | zero => cases hi; intro _ hx; cases hx | succ i => exact henvLt i v hi) (fun _ hu => by cases hu; exact hdecLt ts nvid htsLt)
        rw [hr0eq _ rfl] at hr0m; simpa [MVal.mark, mMax_dec] using hr0m ρ (push Γ (some (DM 0))) (fun i v hi => by cases i with | zero => cases hi; rfl | succ i => exact henv i v hi)
      | succ c1 => cases c1 with
        | zero =>
          obtain ⟨r1, hr1⟩ := Option.isSome_iff_exists.mp hok1; have ⟨hr1eq, _, hr1m⟩ := ih _ body (some (.m ((ts ++ [MAtom.c 1]).map MAtom.dec))) nvid r1 hr1
            (fun i v hi => by cases i with | zero => cases hi; intro _ hx; cases hx | succ i => exact henvLt i v hi)
            (fun _ hu => by cases hu; exact hdecLt _ _ fun x hx => by simp only [mValVars, List.mem_filterMap] at hx; obtain ⟨a1, ha1, hfa⟩ := hx; rcases List.mem_append.mp ha1 with h1 | h2; exact htsLt x (by unfold mValVars; exact List.mem_filterMap.mpr ⟨a1, h1, hfa⟩); simp at h2; subst h2; simp at hfa)
          rw [hr1eq _ rfl] at hr1m
          have hres1 := hr1m ρ (push Γ (some (DM 1))) (fun i v hi => by cases i with | zero => cases hi; rfl | succ i => exact henv i v hi)
          simp only [MVal.mark, mMax_dec, mMax_append, mMax, MAtom.eval] at hres1; rwa [show max 1 0 = 1 by decide] at hres1
        | succ c' =>
          obtain ⟨r2, hr2⟩ := Option.isSome_iff_exists.mp hok2
          let ρ' : Nat → Nat := fun j => if j = nvid then c' else ρ j
          have ⟨hr2eq, _, hr2m⟩ := ih _ body (some (.m ((ts ++ [MAtom.v nvid 2 0]).map MAtom.dec))) (nvid + 1) r2 hr2
            (fun i v hi x hx => by cases i with | zero => cases hi; simp [mValVars] at hx; omega | succ i => exact Nat.lt_succ_of_lt (henvLt i v hi x hx))
            (fun _ hu => by cases hu; exact hdecLt _ _ fun x hx => by simp only [mValVars, List.mem_filterMap] at hx; obtain ⟨a1, ha1, hfa⟩ := hx; rcases List.mem_append.mp ha1 with h1 | h2; exact Nat.lt_succ_of_lt (htsLt x (by unfold mValVars; exact List.mem_filterMap.mpr ⟨a1, h1, hfa⟩)); simp at h2; subst h2; simp at hfa; omega)
          rw [hr2eq _ rfl] at hr2m
          have hres := hr2m ρ' (push Γ (some (DM (c' + 2)))) (fun i v hi => by cases i with
            | zero => cases hi; simp [push, MVal.mark, mMax, MAtom.eval, ρ']
            | succ i =>
              rw [push]; cases v with | div => exact henv i .div hi | m as => simp only [MVal.mark]; rw [mMax_agree ρ' ρ as (fun x hx => by have := henvLt i (.m as) hi x hx; simp [ρ', show x ≠ nvid by omega])]; exact henv i (.m as) hi)
          simp only [MVal.mark, mMax_dec, mMax_append] at hres; rw [mMax_agree ρ' ρ ts (fun x hx => by have := htsLt x hx; simp [ρ', show x ≠ nvid by omega])] at hres; simpa [mMax, MAtom.eval, ρ'] using hres
  cases t with
  | var i => rw [evalMax.eq_def] at h; dsimp only at h; cases hi : env[i]? with | none => simp [hi] at h | some o => cases o with | none => simp [hi] at h | some v => simp only [hi] at h; exact hfin htgtLt h (henvLt i v hi) (fun ρ Γ hΓ => .ref (hΓ i v hi))
  | lam body =>
    rw [evalMax.eq_def] at h; dsimp only at h; cases tgt with
    | some u => cases u with | div => simp at h | m ts =>
        simp only at h; split at h <;> try (cases h; done)
        rename_i hchk; cases Option.some.inj h; exact ⟨(fun _ hu => Option.some.inj hu), htgtLt _ rfl, hlam (htgtLt _ rfl) hchk⟩
    | none =>
      have htryC : ∀ {chk : List MAtom → Bool}, (∀ ts, (∀ x ∈ mValVars (.m ts), x < nvid) → chk ts = true → ∀ ρ Γ, MEnvMatches env ρ Γ → MarkedS RMax PreMax Γ (lam body) (MVal.mark ρ (.m ts))) →
          (if chk [.c 0] then some (.m [.c 0]) else if chk [.c 1] then some (.m [.c 1]) else if chk [.c 2] then some (.m [.c 2]) else none) = some res →
          (∀ u, none = some u → res = u) ∧ (∀ x ∈ mValVars res, x < nvid) ∧ (∀ ρ Γ, MEnvMatches env ρ Γ → MarkedS RMax PreMax Γ (lam body) (res.mark ρ)) := by
        intro chk hc htc
        split at htc
        · cases Option.some.inj htc; exact ⟨(fun _ h => by cases h), (fun _ hx => by cases hx), hc _ (fun _ hx => by cases hx) ‹_›⟩
        · split at htc
          · cases Option.some.inj htc; exact ⟨(fun _ h => by cases h), (fun _ hx => by cases hx), hc _ (fun _ hx => by cases hx) ‹_›⟩
          · split at htc <;> try (cases htc; done)
            cases Option.some.inj htc; exact ⟨(fun _ h => by cases h), (fun _ hx => by cases hx), hc _ (fun _ hx => by cases hx) ‹_›⟩
      simp only at h; cases hb : evalMax fuel (none :: env) body none nvid with
      | some v => cases v with
        | m xs =>
          simp only [hb] at h; split at h
          · rename_i hchk; cases Option.some.inj h
            have ⟨_, hxsLt, _⟩ := ih (none :: env) body none nvid (.m xs) hb (fun i w hi => by cases i with | zero => cases hi | succ i => exact henvLt i w hi) (fun _ h => by cases h)
            have htsLt : ∀ x ∈ mValVars (.m (incAtoms xs)), x < nvid := by
              unfold incAtoms; by_cases hemp : xs.isEmpty = true
              · simp only [hemp]; intro _ hx; cases hx
              · simp only [hemp]; exact mValVars_map (v := .m xs) (fun a x h => by cases a with | c _ => cases h | v _ _ m => cases m <;> exact h) hxsLt
            exact ⟨(fun _ h => by cases h), htsLt, hlam htsLt hchk⟩
          · exact htryC (fun _ hlt hc => hlam hlt hc) h
        | div => simp only [hb] at h; exact htryC (fun _ hlt hc => hlam hlt hc) h
      | none => simp only [hb] at h; exact htryC (fun _ hlt hc => hlam hlt hc) h
  | app f a =>
    rw [evalMax.eq_def] at h; dsimp only at h; cases hf : evalMax fuel env f none nvid with | none => simp [hf] at h | some vf =>
      have ⟨_, hvfLt, hvfM⟩ := ih env f none nvid vf hf henvLt (fun _ h => by cases h)
      cases vf with
      | div => simp only [hf] at h; exact hfin htgtLt h (fun _ hx => by cases hx) (fun ρ Γ hΓ => .ap (hvfM ρ Γ hΓ) .absorb (fun _ hm => by cases hm))
      | m xs =>
        simp only [hf] at h; cases ha : evalMax fuel env a none nvid with | none => simp [ha] at h | some va =>
          have ⟨_, hvaLt, hvaM⟩ := ih env a none nvid va ha henvLt (fun _ h => by cases h)
          simp only [ha] at h; let ys : List MAtom := mValAtoms va
          have hva0 : ∀ ρ Γ, MEnvMatches env ρ Γ → MarkedS RMax PreMax Γ a (DM (mMax ρ ys)) := fun ρ Γ hΓ => by
            cases va with | div => exact .sub (hvaM ρ Γ hΓ) (Or.inr (Or.inl ⟨rfl, by unfold DM; omega⟩)) | m _ => exact hvaM ρ Γ hΓ
          have hysLt : ∀ x ∈ mValVars (.m ys), x < nvid := by cases va with | div => intro _ hx; cases hx | m _ => exact hvaLt
          split at h
          · rename_i hall0
            exact hfin htgtLt h (fun _ hx => by cases hx) (fun ρ Γ hΓ => by
              have h0 := mMax_zero hall0 ρ; rw [mMax_append] at h0; have mf := hvfM ρ Γ hΓ; simp only [MVal.mark] at mf; rw [show mMax ρ xs = 0 by omega] at mf
              have ma := hva0 ρ Γ hΓ; rw [show mMax ρ ys = 0 by change mMax ρ (mValAtoms va) = 0; omega] at ma; exact .ap mf .bang (fun m hm => by cases hm; exact ma))
          · split at h <;> try (cases h; done)
            rename_i _ hpos
            have hxyLt := hdecLt (xs ++ ys) nvid fun x hx => by
              simp only [mValVars, List.mem_filterMap] at hx; obtain ⟨a1, ha1, hfa⟩ := hx
              rcases List.mem_append.mp ha1 with h1 | h2
              · exact hvfLt x (by unfold mValVars; exact List.mem_filterMap.mpr ⟨a1, h1, hfa⟩)
              · exact hysLt x (by unfold mValVars; exact List.mem_filterMap.mpr ⟨a1, h2, hfa⟩)
            exact hfin htgtLt h hxyLt (fun ρ Γ hΓ => by
              have hgt : 0 < mMax ρ xs + mMax ρ (mValAtoms va) := (by have := mMax_pos hpos ρ; rw [mMax_append] at this; omega); have mf := hvfM ρ Γ hΓ; simp only [MVal.mark] at mf; have ma := hva0 ρ Γ hΓ
              have hap : MarkedS RMax PreMax Γ (app f a) (DM (max (mMax ρ xs) (mMax ρ (mValAtoms va)) - 1)) :=
                .ap mf (.step hgt) (fun m hm => by cases hm; exact ma)
              have hmeq : max (mMax ρ xs) (mMax ρ (mValAtoms va)) - 1 = max (mMax ρ xs - 1) (mMax ρ (mValAtoms va) - 1) := (by omega); rw [hmeq] at hap; simpa [MVal.mark, mMax_dec, mMax_append] using hap)
def verifyPMax (t : Term) (pre : List Path) (lams extra : Nat) : Option (PLift (¬ HasNormalForm t)) := do
  let ⟨v, hw⟩ ← walk t pre
  match hl : stripLams lams v with | none => none | some u => match he : stripExtra extra u with | none => none | some w => match hchk : evalMax 48 [] w (some .div) 0 with
    | none => none
    | some res =>
      have ⟨hreq, _, hrm⟩ := evalMax_sound 48 [] w (some .div) 0 res hchk (fun _ _ h => by simp at h) (fun _ hu => by cases hu; intro _ hx; cases hx)
      have hw1 : MarkedS RMax PreMax initial w 1 := by rw [hreq .div rfl] at hrm; exact hrm (fun _ => 0) initial (fun _ _ h => by simp at h)
      have hu1 : MarkedS RMax PreMax initial u 1 := by
        have hs : ∀ n u, stripExtra n u = some w → MarkedS RMax PreMax initial u 1 := fun n => by induction n with | zero => intro u hu; cases hu; exact hw1 | succ _ ih => intro u hu; cases u with | app _ _ => exact .ap (ih _ hu) .absorb (fun _ h => by cases h) | _ => cases hu
        exact hs extra u he
      return ⟨backwards hw (stripLams_bad hl (noNormalFormS safe_RMax preSafe_RMax hu1))⟩
def verifyP (t : Term) (pre : List Path) (lams extra Q : Nat) (rules : List CRule) : Option (PLift (¬ HasNormalForm t)) := do
  let ⟨v, hw⟩ ← walk t pre
  match hl : stripLams lams v with | none => none | some u => match he : stripExtra extra u with
    | none => none
    | some w =>
      if hsafe : isSafe Q rules then
        if habs : extra == 0 || rules.any (· == ⟨1, .c 0, none, 1, .c 0⟩) then
          let initEnv : PEnv := List.replicate lams (some (0, .c 0))
          if hchk : checkSym Q rules 48 4 initEnv w 1 (.c 0) 0 then
            have hQ : 2 ≤ Q := by unfold isSafe at hsafe; simp only [Bool.and_eq_true, decide_eq_true_eq] at hsafe; exact hsafe.1.1
            have hw1 : Marked (Rel Q rules) initial w 1 := by
              simpa [enc, SExpr.eval] using checkSym_sound hsafe 48 4 initEnv w 1 (.c 0) 0 hchk (by omega)
                (fun i q e hi => by simp only [initEnv, List.getElem?_replicate] at hi; split at hi; cases hi; trivial; cases hi) trivial (fun _ => 0) initial
                (fun i q e hi => by simp only [initEnv, List.getElem?_replicate] at hi; split at hi; cases hi; simp [initial, enc, SExpr.eval]; cases hi)
            have hu1 : Marked (Rel Q rules) initial u 1 := by
              cases hex : extra with
              | zero => rw [hex] at he; cases he; exact hw1
              | succ _ =>
                rw [hex] at habs; simp only [beq_iff_eq, List.any_eq_true, Bool.or_eq_true] at habs
                rcases habs with hbad | ⟨rabs, hrabs, hreq⟩
                · omega
                · have hs : ∀ n u, stripExtra n u = some w → Marked (Rel Q rules) initial u 1 := by
                    intro n; induction n with
                    | zero => intro u hu; cases hu; exact hw1
                    | succ _ ih => intro u hu; cases u with | app _ _ => exact .ap (ih _ hu) ⟨rabs, hrabs, 0, (by rw [hreq]; simp [enc, CExpr.eval]), (by rw [hreq]), (by rw [hreq]; simp [enc, CExpr.eval])⟩ (fun _ hm => by cases hm) | _ => cases hu
                  exact hs extra u he
            return ⟨backwards hw (stripLams_bad hl (noNormalForm (safe_Rel hsafe) hu1))⟩
          else none
        else none
      else none
def verifiedP (n : Nat) (pre : List Path) (lams extra Q : Nat) (rules : List CRule) : Option (PLift (∃ t, readLid n = some t ∧ ¬ HasNormalForm t)) := do
  match dec : readLid n with | none => none | some t => let ⟨h⟩ ← verifyP t pre lams extra Q rules; return ⟨t, dec, h⟩

-- ============================================================================
-- Part 2: Generalized Rate-Guard Evaluator over `(r, k)` (Tag `G`)
-- ============================================================================
structure RLin where
  c : Nat
  vs : List Nat
  deriving DecidableEq
namespace RLin
def const (c : Nat) : RLin := ⟨c, []⟩
def var (v : Nat) : RLin := ⟨0, [v]⟩
def eval (ρ : Nat → Nat) (e : RLin) : Nat := e.c + (e.vs.map ρ).sum
def add (e1 e2 : RLin) : RLin := ⟨e1.c + e2.c, e1.vs ++ e2.vs⟩
def addConst (e : RLin) (k : Nat) : RLin := ⟨e.c + k, e.vs⟩
def scale2 (e : RLin) : RLin := ⟨e.c + e.c, e.vs ++ e.vs⟩
def pred (e : RLin) : RLin := ⟨e.c - 1, e.vs⟩
theorem eval_const (ρ c) : (const c).eval ρ = c := by simp [const, eval]
theorem eval_add (ρ e1 e2) : (add e1 e2).eval ρ = e1.eval ρ + e2.eval ρ := by simp [add, eval, List.map_append, List.sum_append]; omega
theorem eval_addConst (ρ e k) : (addConst e k).eval ρ = e.eval ρ + k := by simp [addConst, eval]; omega
def remOne (x : Nat) : List Nat → Option (List Nat) | [] => none | y :: ys => if y == x then some ys else (remOne x ys).map (y :: ·)
theorem remOne_sum (ρ : Nat → Nat) (x : Nat) : ∀ {ys zs}, remOne x ys = some zs → (ys.map ρ).sum = ρ x + (zs.map ρ).sum
  | [], _, h => by cases h
  | y :: ys, zs, h => by simp only [remOne] at h; split at h; rename_i heq; cases Option.some.inj h; simp [(beq_iff_eq ..).mp heq]; cases hr : remOne x ys with | none => simp [hr] at h | some ws => simp [hr] at h; subst h; have := remOne_sum ρ x hr; simp only [List.map_cons, List.sum_cons]; omega
def subVs : List Nat → List Nat → Option (List Nat) | [], ys => some ys | x :: xs, ys => match remOne x ys with | none => none | some ys' => subVs xs ys'
theorem subVs_sum (ρ : Nat → Nat) : ∀ {xs ys zs}, subVs xs ys = some zs → (xs.map ρ).sum + (zs.map ρ).sum = (ys.map ρ).sum
  | [], _, _, h => by cases h; simp
  | x :: xs, ys, zs, h => by simp only [subVs] at h; cases hr : remOne x ys with | none => simp [hr] at h | some ys' => simp [hr] at h; have h1 := remOne_sum ρ x hr; have h2 := subVs_sum ρ h; simp only [List.map_cons, List.sum_cons]; omega
def le (e1 e2 : RLin) : Bool := decide (e1.c ≤ e2.c) && (subVs e1.vs e2.vs).isSome
theorem le_sound {e1 e2} (h : le e1 e2 = true) (ρ) : e1.eval ρ ≤ e2.eval ρ := by
  unfold le at h; simp only [Bool.and_eq_true, decide_eq_true_eq] at h; cases hs : subVs e1.vs e2.vs with | none => simp [hs] at h | some _ => have := subVs_sum ρ hs; unfold eval; omega
def subst (e : RLin) (v : Nat) (repl : RLin) : RLin := e.vs.foldl (fun acc w => if w == v then add acc repl else ⟨acc.c, acc.vs ++ [w]⟩) ⟨e.c, []⟩
theorem subst_eval (e : RLin) (v : Nat) (repl : RLin) (ρ : Nat → Nat) : (e.subst v repl).eval ρ = e.eval (fun i => if i = v then repl.eval ρ else ρ i) := by
  have hfold : ∀ (ws : List Nat) (acc : RLin), (ws.foldl (fun a w => if w == v then add a repl else ⟨a.c, a.vs ++ [w]⟩) acc).eval ρ = acc.eval ρ + (ws.map (fun i => if i = v then repl.eval ρ else ρ i)).sum := by
    intro ws; induction ws with | nil => intro _; simp | cons w ws ih => intro acc; simp only [List.foldl_cons, List.map_cons, List.sum_cons]; rw [ih]; by_cases hw : w = v; simp [hw, eval_add]; omega; simp [beq_false_of_ne hw, hw, eval, List.map_append, List.sum_append]; omega
  unfold subst; rw [hfold]; simp [eval]
theorem eval_agree (ρ1 ρ2 : Nat → Nat) (e : RLin) (h : ∀ x ∈ e.vs, ρ1 x = ρ2 x) : e.eval ρ1 = e.eval ρ2 := by
  unfold eval; congr 1; cases e with | mk c vs => simp only at h ⊢; induction vs with | nil => rfl | cons w ws ih => simp only [List.map_cons, List.sum_cons]; rw [h w (List.mem_cons_self ..), ih fun x hx => h x (List.mem_cons_of_mem w hx)]
end RLin
inductive Policy where | plain | sumGuard | midClamp deriving DecidableEq
def gGuard (pol : Policy) (rate s k : Nat) : Bool := match pol with | .plain => true | .sumGuard => (s == 0) || decide (rate ≤ s + k) | .midClamp => (k == 0) || (s == 0) || decide (rate ≤ k) || decide (k < s)
def gDrop (pol : Policy) (rate s k : Nat) : Nat := if rate ≤ k then C s (k - rate) else match pol with | .midClamp => if k > 0 && s > 0 then C s 0 else 1 | _ => 1
inductive GR (pol : Policy) : Rule where | base : GR pol 1 (some 0) 1 | absorb : GR pol 1 none 1 | unwrap : GR pol (C r (k + 1)) none (C r k) | call : gGuard pol (r + 1) s k = true → GR pol (C (r + 1) 0) (some (C s k)) (gDrop pol (r + 1) s k)
theorem gSafe (pol : Policy) : Safe (GR pol) where one := .base; zero := by intro a b h; generalize he : (0 : Nat) = z at h; cases h with | @unwrap r k => have := C_pos r (k + 1); omega | @call r _ _ _ => have := C_pos (r + 1) 0; omega | _ => contradiction
abbrev GM (pol : Policy) := Marked (GR pol)
theorem gWrap {pol Γ t r k} (h : GM pol (push Γ none) t (C r k)) : GM pol Γ (lam t) (C r (k + 1)) := by apply Marked.abs (Nat.ne_of_gt (C_pos _ _)); intro a b rel; generalize he : C r (k + 1) = z at rel; cases rel with | base | absorb => have := C_inj (s := 0) (l := 0) he; omega | call _ => have := C_inj he; omega | unwrap => obtain ⟨rfl, e⟩ := C_inj he; cases Nat.succ.inj e; exact h
theorem gQuiet {pol Γ t} (h : GM pol (push Γ none) t 1) : GM pol Γ (lam t) 1 := by apply Marked.abs (by decide); intro a b rel; generalize he : (1 : Nat) = z at rel; cases rel with | base | absorb => exact Limb.Theory.Unitaries.enlarge h (fun i j hi => by cases i with | zero => contradiction | succ i => exact hi) | unwrap | call _ => have := C_inj (r := 0) (k := 0) he; omega
theorem gFunc {pol Γ t r} (h : ∀ s k, gGuard pol (r + 1) s k = true → GM pol (push Γ (some (C s k))) t (gDrop pol (r + 1) s k)) : GM pol Γ (lam t) (C (r + 1) 0) := by apply Marked.abs (Nat.ne_of_gt (C_pos _ _)); intro a b rel; generalize he : C (r + 1) 0 = z at rel; cases rel with | base | absorb => have := C_inj (s := 0) (l := 0) he; omega | unwrap => have := C_inj he; omega | call hg => obtain ⟨e1, _⟩ := C_inj he; cases Nat.succ.inj e1; exact h _ _ hg
theorem gPeel {pol Γ f a r k} (hf : GM pol Γ f (C r (k + 1))) : GM pol Γ (app f a) (C r k) := .ap hf .unwrap (fun _ h => by cases h)
theorem gIgnore {pol Γ f a} (hf : GM pol Γ f 1) : GM pol Γ (app f a) 1 := .ap hf .absorb (fun _ h => by cases h)
theorem gCall {pol Γ f a r s k} (hf : GM pol Γ f (C (r + 1) 0)) (ha : GM pol Γ a (C s k)) (hg : gGuard pol (r + 1) s k = true) : GM pol Γ (app f a) (gDrop pol (r + 1) s k) := .ap hf (.call hg) (fun _ h => by cases h; exact ha)
def LbsOk (lbs : List RLin) (ρ : Nat → Nat) : Prop := ∀ (i : Nat) (lb : RLin), lbs[i]? = some lb → lb.eval ρ ≤ ρ i
def relaxOne (lbs : List RLin) (v : Nat) (e : RLin) : RLin := match lbs[v]? with | none => e | some lb => e.subst v lb
theorem relaxOne_le (lbs : List RLin) (v : Nat) (e : RLin) (ρ : Nat → Nat) (hlb : LbsOk lbs ρ) : (relaxOne lbs v e).eval ρ ≤ e.eval ρ := by
  unfold relaxOne; cases hl : lbs[v]? with | none => exact Nat.le_refl _ | some lb =>
    have hle := hlb v lb hl; rw [RLin.subst_eval]; unfold RLin.eval; apply Nat.add_le_add_left; cases e with | mk _ ws =>
    induction ws with | nil => exact Nat.le_refl _ | cons w ws ih => simp only [List.map_cons, List.sum_cons]; by_cases hw : w = v; subst hw; simp only [↓reduceIte]; exact Nat.add_le_add hle ih; simp only [hw, ↓reduceIte]; exact Nat.add_le_add_left ih _
def leRateStep (lbs : List RLin) : Nat → RLin → RLin → Bool
  | 0, lhs, rhs => lhs.le rhs
  | fuel + 1, lhs, rhs => if lhs.le rhs then true else match rhs.vs.find? (fun v => !(lhs.vs.contains v) && lbs[v]?.isSome) with | some v => leRateStep lbs fuel lhs (relaxOne lbs v rhs) | none => match rhs.vs.find? (fun v => lbs[v]?.isSome) with | some v => leRateStep lbs fuel lhs (relaxOne lbs v rhs) | none => false
theorem leRateStep_sound (lbs : List RLin) : ∀ fuel lhs rhs, leRateStep lbs fuel lhs rhs = true → ∀ ρ, LbsOk lbs ρ → lhs.eval ρ ≤ rhs.eval ρ
  | 0, _, _, h, ρ, _ => RLin.le_sound h ρ
  | fuel + 1, lhs, rhs, h, ρ, hlb => by
    simp only [leRateStep] at h; split at h; exact RLin.le_sound ‹_› ρ
    split at h; exact Nat.le_trans (leRateStep_sound lbs fuel lhs _ h ρ hlb) (relaxOne_le lbs _ rhs ρ hlb)
    split at h <;> try (cases h; done)
    exact Nat.le_trans (leRateStep_sound lbs fuel lhs _ h ρ hlb) (relaxOne_le lbs _ rhs ρ hlb)
def leRate (lbs : List RLin) (lhs rhs : RLin) : Bool := leRateStep lbs (lbs.length * 3 + 2) lhs rhs
theorem leRate_sound {lbs lhs rhs} (h : leRate lbs lhs rhs = true) (ρ) (hlb : LbsOk lbs ρ) : lhs.eval ρ ≤ rhs.eval ρ := leRateStep_sound lbs _ lhs rhs h ρ hlb
theorem gDrop_chain {pol Γ f a r' m s k R} (hnmc : pol ≠ .midClamp) (hg : gGuard pol R s k = true) (hle : m + (r' + 1) ≤ R) (hf : GM pol Γ f (C (r' + 1) 0)) (ha : GM pol Γ a (if m == 0 then C s k else gDrop pol m s k)) : GM pol Γ (app f a) (gDrop pol (m + (r' + 1)) s k) := by
  have hmk_g : ∀ d, d ≤ m → d ≤ k → gGuard pol (r' + 1) s (k - d) = true := fun d _ _ => by
    cases pol with
    | plain => rfl | midClamp => exact absurd rfl hnmc
    | sumGuard => simp only [gGuard, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hg ⊢; rcases hg with h0 | hleR; exact Or.inl h0; exact Or.inr (by omega)
  by_cases hm0 : m = 0
  · subst hm0; simp only [BEq.refl, ↓reduceIte, Nat.zero_add] at ha ⊢; exact gCall hf ha (by simpa using hmk_g 0 (Nat.le_refl 0) (Nat.zero_le k))
  · have hmB : (m == 0) = false := beq_false_of_ne hm0; simp only [hmB, Bool.false_eq_true, ↓reduceIte] at ha
    cases pol with | midClamp => exact absurd rfl hnmc | plain | sumGuard =>
      unfold gDrop at ha ⊢; by_cases hmk : m ≤ k
      · simp only [hmk, ↓reduceIte] at ha; have hres := gCall hf ha (hmk_g m (Nat.le_refl m) hmk); unfold gDrop at hres
        by_cases hmr : m + (r' + 1) ≤ k
        · simp only [hmr, ↓reduceIte]; simp only [show r' + 1 ≤ k - m by omega, ↓reduceIte] at hres; simpa [show k - m - (r' + 1) = k - (m + (r' + 1)) by omega] using hres
        · simp only [hmr, ↓reduceIte]; simpa [show ¬ (r' + 1 ≤ k - m) by omega] using hres
      · simp only [hmk, ↓reduceIte] at ha; simp only [show ¬ (m + (r' + 1) ≤ k) by omega, ↓reduceIte]; simpa [gDrop] using gCall hf (by simpa [C] using ha) (by simp [gGuard] : gGuard _ (r' + 1) 0 0 = true)
theorem gDrop_midStep {Γ f a m s k R} (hk : 1 ≤ k) (_hm1 : 1 ≤ m) (hle : m + 1 ≤ R) (hg : gGuard .midClamp R s k = true) (hf : GM .midClamp Γ f (gDrop .midClamp m s k)) (ha : GM .midClamp Γ a (C s (k + 1))) : GM .midClamp Γ (app f a) (gDrop .midClamp (m + 1) s k) := by
  unfold gDrop at hf ⊢; by_cases hgt : m + 1 ≤ k
  · simp only [show m ≤ k by omega, ↓reduceIte] at hf; simp only [hgt, ↓reduceIte]; rw [show k - m = (k - (m + 1)) + 1 by omega] at hf; exact gPeel hf
  · simp only [hgt, ↓reduceIte]
    have hks : s = 0 ∨ k < s := by simp only [gGuard, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hg; rcases hg with ((h1 | h2) | h3) | h4; omega; exact Or.inl h2; omega; exact Or.inr h4
    rcases hks with rfl | hks
    · simp only [Nat.lt_irrefl, decide_false, Bool.and_false]
      by_cases hmk : m ≤ k
      · simp only [hmk, ↓reduceIte] at hf; rw [show k - m = 0 by omega] at hf; exact gIgnore hf
      · simp only [hmk, ↓reduceIte, Nat.lt_irrefl, decide_false, Bool.and_false] at hf; exact gIgnore hf
    · have hkpos : k > 0 ∧ s > 0 := ⟨by omega, by omega⟩; simp only [decide_eq_true hkpos.1, decide_eq_true hkpos.2, Bool.and_self, ↓reduceIte]; obtain ⟨s', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : s ≠ 0)
      have hmf0 : GM .midClamp Γ f (C (s' + 1) 0) := by
        by_cases hmk : m ≤ k
        · simp only [hmk, ↓reduceIte] at hf; rwa [show k - m = 0 by omega] at hf
        · simpa [hmk, decide_eq_true hkpos.1, decide_eq_true hkpos.2] using hf
      have hgr : gGuard .midClamp (s' + 1) (s' + 1) (k + 1) = true := by
        simp only [gGuard, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq]
        by_cases he : k + 1 = s' + 1
        · exact Or.inl (Or.inr (by omega))
        · exact Or.inr (by omega)
      have hc := gCall hmf0 ha hgr; unfold gDrop at hc
      by_cases he : s' + 1 ≤ k + 1
      · simp only [he, ↓reduceIte] at hc; simpa [show k + 1 - (s' + 1) = 0 by omega] using hc
      · have hk1 : k + 1 > 0 ∧ s' + 1 > 0 := ⟨by omega, by omega⟩; simpa [he, decide_eq_true hk1.1, decide_eq_true hk1.2] using hc
inductive GArgVal where | quiet | fixed (r : RLin) (k : Nat) | sym (plus : Nat) (minus : RLin) deriving DecidableEq
def GArgVal.mark (pol : Policy) (ρ : Nat → Nat) (s k : Nat) : GArgVal → Nat
  | .quiet => 1 | .fixed r j => C (r.eval ρ) j | .sym p m => if m.eval ρ == 0 then C s (k + p) else gDrop pol (m.eval ρ) s (k + p)
def evalGArg (pol : Policy) (lbs : List RLin) (R : RLin) (d : Nat) (env : List (Option (RLin × Nat))) : Term → Option GArgVal
  | var i => if i == d then some (.sym 0 (RLin.const 0)) else if i < d then none else match env[i - d - 1]? with | some (some (r, k)) => if r == RLin.const 0 && k == 0 then some .quiet else some (.fixed r k) | _ => none
  | lam b => match evalGArg pol lbs R (d + 1) env b with | some .quiet => some .quiet | some (.fixed r k) => some (.fixed r (k + 1)) | some (.sym p m) => if m == RLin.const 0 then some (.sym (p + 1) (RLin.const 0)) else if p == 0 && m == RLin.const 1 then some (.sym 0 (RLin.const 0)) else none | none => none
  | app f a => match evalGArg pol lbs R d env f with
    | some .quiet => some .quiet | some (.fixed r (k + 1)) => some (.fixed r k) | some (.sym (p + 1) m) => if m == RLin.const 0 then some (.sym p (RLin.const 0)) else none
    | some (.sym 0 m) =>
      if m == RLin.const 0 then if leRate lbs (RLin.const 1) R then some (.sym 0 (RLin.const 1)) else none
      else if pol == .midClamp then match evalGArg pol lbs R d env a with | some (.sym 1 ma) => if ma == RLin.const 0 && leRate lbs (RLin.const 1) m && leRate lbs (m.addConst 1) R then some (.sym 0 (m.addConst 1)) else none | _ => none
      else none
    | some (.fixed r 0) =>
      if leRate lbs (RLin.const 1) r then match evalGArg pol lbs R d env a with
        | some .quiet => some .quiet
        | some (.sym p m) =>
          if m == RLin.const 0 then
            if pol == .midClamp then if p == 0 && leRate lbs r R then some (.sym 0 r) else none
            else if p == 0 && leRate lbs r R then some (.sym 0 r)
            else if p == 1 && 1 ≤ r.c && leRate lbs (RLin.const 1) r.pred && leRate lbs r (R.addConst 1) then some (.sym 0 r.pred) else none
          else if p == 0 && pol != .midClamp && leRate lbs (RLin.add m r) R then some (.sym 0 (RLin.add m r)) else none
        | _ => none
      else none
    | none => none
theorem evalGArg_sound {pol lbs R d env t v} (h : evalGArg pol lbs R d env t = some v) (ρ : Nat → Nat) (hlb : LbsOk lbs ρ) (s k : Nat) (hk : 1 ≤ k) (_hRpos : 1 ≤ R.eval ρ) (hg : gGuard pol (R.eval ρ) s k = true) (Γ : Env) (hd : Γ d (C s k)) (he : ∀ (i : Nat) (r : RLin) j, env[i]? = some (some (r, j)) → Γ (d + 1 + i) (C (r.eval ρ) j)) : GM pol Γ t (v.mark pol ρ s k) := by
  induction t generalizing d Γ v with
  | var i =>
    simp only [evalGArg] at h; split at h
    · rename_i eq; cases Option.some.inj h; simpa [GArgVal.mark, RLin.const, RLin.eval] using Marked.ref ((beq_iff_eq ..).mp eq ▸ hd)
    · split at h <;> try (cases h; done)
      rename_i hne _; cases hl : env[i - d - 1]? with | none => simp [hl] at h | some o => cases o with | none => simp [hl] at h | some p =>
        simp only [hl] at h; have eq : d + 1 + (i - d - 1) = i := by have : i ≠ d := fun e => hne ((beq_iff_eq ..).mpr e); omega
        split at h
        · rename_i hz; cases Option.some.inj h; simp only [Bool.and_eq_true, beq_iff_eq] at hz; have h1 := he (i - d - 1) p.1 p.2 hl; rw [hz.1, hz.2, eq] at h1; simpa [GArgVal.mark, RLin.const, RLin.eval, C] using Marked.ref h1
        · cases Option.some.inj h; exact Marked.ref (eq ▸ he _ _ _ hl)
  | lam b ih =>
    simp only [evalGArg] at h; cases hb : evalGArg pol lbs R (d + 1) env b with | none => simp [hb] at h | some bv =>
      have sub := ih hb (push Γ none) hd (fun i r j hi => by rw [show d + 1 + 1 + i = (d + 1 + i) + 1 by omega]; exact he i r j hi)
      cases bv with | quiet => simp [hb] at h; subst h; exact gQuiet sub | fixed _ _ => simp [hb] at h; subst h; exact gWrap sub | sym _ _ =>
        simp only [hb] at h; split at h
        · rename_i hm0; cases Option.some.inj h; have hm := (beq_iff_eq ..).mp hm0; subst hm
          simp only [GArgVal.mark, RLin.const, RLin.eval, List.map_nil, List.sum_nil, Nat.add_zero, BEq.refl, ↓reduceIte] at sub ⊢; exact gWrap sub
        · split at h <;> try (cases h; done)
          rename_i _ h01; cases Option.some.inj h; simp only [Bool.and_eq_true, beq_iff_eq] at h01; rcases h01 with ⟨rfl, rfl⟩
          obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0); simp only [GArgVal.mark, RLin.const, RLin.eval, List.map_nil, List.sum_nil, Nat.add_zero, gDrop] at sub ⊢
          simp only [Nat.one_ne_zero, beq_iff_eq, ↓reduceIte, show 1 ≤ k' + 1 by omega, Nat.add_sub_cancel] at sub; simpa using gWrap sub
  | app f a il ir =>
    simp only [evalGArg] at h; cases hf : evalGArg pol lbs R d env f with | none => simp [hf] at h | some fv =>
      have mf := il hf Γ hd he; cases fv with
      | quiet => simp [hf] at h; subst h; exact gIgnore mf
      | fixed r j => cases j with | succ _ => simp [hf] at h; subst h; exact gPeel mf | zero =>
          simp only [GArgVal.mark] at mf; simp only [hf] at h; split at h <;> try (cases h; done)
          rename_i hr1; have hrpos : 1 ≤ r.eval ρ := (by have := leRate_sound hr1 ρ hlb; simpa [RLin.const, RLin.eval] using this); obtain ⟨r', hr'⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r.eval ρ ≠ 0); rw [hr'] at mf
          cases ha : evalGArg pol lbs R d env a with | none => simp [ha] at h | some av =>
            have ma := ir ha Γ hd he; cases av with
            | fixed _ _ => simp [ha] at h
            | quiet =>
              simp [ha] at h; subst h
              have hg0 : gGuard pol (r' + 1) 0 0 = true := by cases pol <;> simp [gGuard]
              have hd0 : gDrop pol (r' + 1) 0 0 = 1 := by cases pol <;> simp [gDrop]
              simpa [GArgVal.mark, hd0] using gCall mf (by simpa [GArgVal.mark, C] using ma) hg0
            | sym p m =>
              simp only [ha] at h; split at h
              · rename_i hm0; have hm := (beq_iff_eq ..).mp hm0; subst hm; simp only [GArgVal.mark, RLin.const, RLin.eval, List.map_nil, List.sum_nil, Nat.add_zero, BEq.refl, ↓reduceIte] at ma
                split at h
                · rename_i hmc; have hpol := (beq_iff_eq ..).mp hmc; subst hpol; split at h <;> try (cases h; done)
                  rename_i hcond; cases Option.some.inj h; simp only [Bool.and_eq_true, beq_iff_eq] at hcond; obtain ⟨rfl, hrle⟩ := hcond; have hle := leRate_sound hrle ρ hlb
                  have hgr : gGuard .midClamp (r' + 1) s k = true := by simp only [gGuard, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hg ⊢; rcases hg with ((h1 | h2) | h3) | h4; exact Or.inl (Or.inl (Or.inl h1)); exact Or.inl (Or.inl (Or.inr h2)); exact Or.inl (Or.inr (by omega)); exact Or.inr h4
                  simp only [GArgVal.mark, Nat.add_zero, hr']; exact gCall mf ma hgr
                · rename_i hnmc; split at h
                  · rename_i hcond; cases Option.some.inj h; simp only [Bool.and_eq_true, beq_iff_eq] at hcond; obtain ⟨rfl, hrle⟩ := hcond; have hle := leRate_sound hrle ρ hlb
                    have hgr : gGuard pol (r' + 1) s k = true := by cases pol with | plain => rfl | midClamp => simp at hnmc | sumGuard => simp only [gGuard, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hg ⊢; rcases hg with h0 | hleR; exact Or.inl h0; exact Or.inr (by omega)
                    simp only [GArgVal.mark, Nat.add_zero, hr']; exact gCall mf ma hgr
                  · split at h <;> try (cases h; done)
                    rename_i _ hcond; cases Option.some.inj h; simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hcond
                    obtain ⟨⟨⟨rfl, hrc⟩, hpr1⟩, hleR⟩ := hcond; have hleR' := leRate_sound hleR ρ hlb; rw [RLin.eval_addConst] at hleR'; have hprPos : 1 ≤ r.pred.eval ρ := by have := leRate_sound hpr1 ρ hlb; simpa [RLin.const, RLin.eval] using this
                    have hprEq : r.pred.eval ρ = r' := by cases r with | mk c vs => simp [RLin.pred, RLin.eval] at hr' hrc ⊢; omega
                    have hgr : gGuard pol (r' + 1) s (k + 1) = true := by cases pol with | plain => rfl | midClamp => simp at hnmc | sumGuard => simp only [gGuard, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hg ⊢; rcases hg with h0 | hle; exact Or.inl h0; exact Or.inr (by omega)
                    have hc := gCall mf ma hgr
                    have hgdEq : gDrop pol (r' + 1) s (k + 1) = gDrop pol r' s k := by cases pol with | midClamp => simp at hnmc | plain | sumGuard => unfold gDrop; by_cases hle : r' ≤ k; simp only [hle, show r' + 1 ≤ k + 1 by omega, ↓reduceIte, show k + 1 - (r' + 1) = k - r' by omega]; simp only [hle, show ¬ (r' + 1 ≤ k + 1) by omega, ↓reduceIte]
                    rw [hgdEq] at hc; have hne0 : (r' == 0) = false := beq_false_of_ne (by omega); simpa [GArgVal.mark, hprEq, hne0] using hc
              · split at h <;> try (cases h; done)
                rename_i hcond; cases Option.some.inj h; simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hcond
                obtain ⟨⟨rfl, hnmc⟩, hle⟩ := hcond; have hle' := leRate_sound hle ρ hlb; rw [RLin.eval_add] at hle'; simp only [GArgVal.mark, Nat.add_zero, RLin.eval_add, hr']; exact gDrop_chain hnmc hg (by omega) mf (by simpa [GArgVal.mark] using ma)
      | sym p m => cases p with
        | succ _ =>
          simp only [hf] at h; split at h <;> try (cases h; done)
          rename_i hm0; cases Option.some.inj h; have hm := (beq_iff_eq ..).mp hm0; subst hm
          simp only [GArgVal.mark, RLin.const, RLin.eval, List.map_nil, List.sum_nil, Nat.add_zero, BEq.refl, ↓reduceIte] at mf ⊢; exact gPeel mf
        | zero =>
          simp only [hf] at h; split at h
          · rename_i hm0; have hm := (beq_iff_eq ..).mp hm0; subst hm; split at h <;> try (cases h; done)
            cases Option.some.inj h; obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
            simp only [GArgVal.mark, RLin.const, RLin.eval, List.map_nil, List.sum_nil, Nat.add_zero, BEq.refl, ↓reduceIte, gDrop] at mf ⊢; simp only [show 1 ≤ k' + 1 by omega, ↓reduceIte, Nat.add_sub_cancel]; exact gPeel mf
          · split at h <;> try (cases h; done)
            rename_i hmc; have hpol := (beq_iff_eq ..).mp hmc; subst hpol
            cases ha : evalGArg .midClamp lbs R d env a with | none => simp [ha] at h | some av => cases av with | quiet | fixed _ _ => simp [ha] at h | sym pa ma => cases pa with
              | zero => simp [ha] at h | succ pa' => cases pa' with | succ _ => simp [ha] at h | zero =>
                simp only [ha] at h; split at h <;> try (cases h; done)
                rename_i hcond; cases Option.some.inj h; simp only [Bool.and_eq_true, beq_iff_eq] at hcond; obtain ⟨⟨rfl, hm1⟩, hleR⟩ := hcond; have ma := ir ha Γ hd he
                have hmpos : 1 ≤ m.eval ρ := (by have := leRate_sound hm1 ρ hlb; simpa [RLin.const, RLin.eval] using this); have hmleR : m.eval ρ + 1 ≤ R.eval ρ := (by have := leRate_sound hleR ρ hlb; rwa [RLin.eval_addConst] at this)
                simp only [GArgVal.mark, beq_false_of_ne (by omega : m.eval ρ ≠ 0), Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at mf; simp only [GArgVal.mark, RLin.const, RLin.eval, List.map_nil, List.sum_nil, Nat.add_zero, BEq.refl, ↓reduceIte] at ma
                simp only [GArgVal.mark, Nat.add_zero, RLin.eval_addConst]; exact gDrop_midStep hk hmpos hmleR hg mf ma
def gGuardSym (pol : Policy) (lbs : List RLin) (rf ra : RLin) (ka : Nat) : Bool := match pol with | .plain => true | .sumGuard => (ra == RLin.const 0) || leRate lbs rf (ra.addConst ka) | .midClamp => (ka == 0) || (ra == RLin.const 0) || leRate lbs rf (RLin.const ka) || leRate lbs (RLin.const (ka + 1)) ra
def rateXExpr (n : Nat) (R : RLin) : RLin := if 1 ≤ R.c then ⟨1, [n]⟩ else RLin.var n
def rateLbNew (pol : Policy) (R : RLin) : RLin :=
  if pol == .sumGuard then (if 1 ≤ R.c then R.pred else R) else (if 1 ≤ R.c then RLin.const 0 else RLin.const 1)
def isSymEq (R : RLin) : Option GArgVal → Bool | some (.sym 0 m) => m == R | _ => false
def evalG (pol : Policy) : Nat → List RLin → List (Option (RLin × Nat)) → Term → Option (RLin × Nat)
  | 0, _, _, _ => none
  | fuel + 1, lbs, env, t => match t with
    | var i => match env[i]? with | some (some p) => some p | _ => none
    | lam body => match evalG pol fuel lbs (none :: env) body with
      | some (r, k) => if r == RLin.const 0 && k == 0 then some (RLin.const 0, 0) else some (r, k + 1)
      | none =>
        let cands : List RLin := [RLin.const 1] ++ env.filterMap (Option.map Prod.fst) ++ env.filterMap (Option.map fun p => p.1.addConst 1) ++ env.filterMap (Option.map fun p => RLin.scale2 p.1) ++ env.filterMap (Option.map fun p => p.1.pred)
        let rec tryRates : List RLin → Option (RLin × Nat)
          | [] => none
          | R :: rs =>
            let ok := R.vs.all (· < lbs.length) && leRate lbs (RLin.const 1) R && (evalG pol fuel lbs (some (RLin.const 0, 0) :: env) body == some (RLin.const 0, 0)) && (evalG pol fuel (lbs ++ [rateLbNew pol R]) (some (rateXExpr lbs.length R, 0) :: env) body == some (RLin.const 0, 0)) && isSymEq R (evalGArg pol lbs R 0 env body)
            if ok then some (R, 0) else tryRates rs
        tryRates cands
    | app f a => match evalG pol fuel lbs env f with
      | none => none
      | some (rf, kf) =>
        if rf == RLin.const 0 && kf == 0 then some (RLin.const 0, 0) else match kf with
        | k' + 1 => some (rf, k')
        | 0 => if !leRate lbs (RLin.const 1) rf then none else match evalG pol fuel lbs env a with
          | none => none
          | some (ra, ka) =>
            if ra == RLin.const 0 && ka == 0 then some (RLin.const 0, 0)
            else if !gGuardSym pol lbs rf ra ka then none else if ka == 0 then some (RLin.const 0, 0)
            else if leRate lbs (RLin.const (ka + 1)) rf then match pol with | .midClamp => if leRate lbs (RLin.const 1) ra then some (ra, 0) else if ra == RLin.const 0 then some (RLin.const 0, 0) else none | _ => some (RLin.const 0, 0)
            else if pol == .midClamp && ka == 1 && leRate lbs (RLin.const 1) ra then some (ra, 0)
            else match rf with | ⟨c, []⟩ => if c ≤ ka then some (ra, ka - c) else none | _ => none
theorem evalG_sound {pol} : ∀ fuel lbs env t res, evalG pol fuel lbs env t = some res → (∀ (i : Nat) (lb : RLin), lbs[i]? = some lb → ∀ x ∈ lb.vs, x < lbs.length) → (∀ (i : Nat) (r : RLin) k, env[i]? = some (some (r, k)) → ∀ x ∈ r.vs, x < lbs.length) → ∀ ρ Γ, LbsOk lbs ρ → (∀ (i : Nat) (r : RLin) k, env[i]? = some (some (r, k)) → Γ i (C (r.eval ρ) k)) → GM pol Γ t (C (res.1.eval ρ) res.2) := by
  intro fuel; induction fuel with | zero => intro _ _ _ _ h; simp [evalG] at h | succ fuel ih =>
  intro lbs env t res h hlbV henvV ρ Γ hlb henv; cases t with
  | var i => simp only [evalG] at h; cases hi : env[i]? with | none => simp [hi] at h | some o => cases o with | none => simp [hi] at h | some p => simp [hi] at h; subst h; exact .ref (henv i p.1 p.2 hi)
  | lam body =>
    simp only [evalG] at h; cases hb : evalG pol fuel lbs (none :: env) body with
    | some p =>
      simp only [hb] at h
      have hsub := ih lbs (none :: env) body p hb hlbV (fun i r k hi => by cases i with | zero => cases hi | succ i => exact henvV i r k hi) ρ (push Γ none) hlb (fun i r k hi => by cases i with | zero => cases hi | succ i => exact henv i r k hi)
      split at h
      · rename_i hz; cases Option.some.inj h; simp only [Bool.and_eq_true, beq_iff_eq] at hz; rw [hz.1, hz.2] at hsub; simpa [RLin.const, RLin.eval, C] using gQuiet (by simpa [RLin.const, RLin.eval, C] using hsub)
      · cases Option.some.inj h; exact gWrap hsub
    | none =>
      simp only [hb] at h; suffices ∀ rs, evalG.tryRates pol fuel lbs env body rs = some res → GM pol Γ (lam body) (C (res.1.eval ρ) res.2) from this _ h
      intro rs; induction rs with | nil => intro ht; simp [evalG.tryRates] at ht | cons R rs' ihr =>
      intro ht; simp only [evalG.tryRates] at ht; split at ht
      · rename_i hok; cases Option.some.inj ht; simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, decide_eq_true_eq] at hok
        obtain ⟨⟨⟨⟨hokV, hokPos⟩, hok0⟩, hokS⟩, hokK⟩ := hok; have hRpos : 1 ≤ R.eval ρ := by have := leRate_sound hokPos ρ hlb; simpa [RLin.const, RLin.eval] using this
        obtain ⟨r', hr'⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : R.eval ρ ≠ 0); rw [hr']; apply gFunc; intro s k hgd
        cases k with
        | zero => cases s with
          | zero =>
            rw [show gDrop pol (r' + 1) 0 0 = 1 by cases pol <;> simp [gDrop]]
            simpa [RLin.const, RLin.eval, C] using ih lbs (some (RLin.const 0, 0) :: env) body (RLin.const 0, 0) hok0 hlbV
              (fun i r j hi => by cases i with | zero => cases hi; intro _ hx; cases hx | succ i => exact henvV i r j hi) ρ (push Γ (some (C 0 0))) hlb
              (fun i r j hi => by cases i with | zero => cases hi; simp [push, RLin.const, RLin.eval] | succ i => exact henv i r j hi)
          | succ s' =>
            rw [show gDrop pol (r' + 1) (s' + 1) 0 = 1 by cases pol <;> simp [gDrop]]
            let vNew := lbs.length; let xExpr := rateXExpr vNew R; let lbNew := rateLbNew pol R
            let ρ' : Nat → Nat := fun i => if i = vNew then (if 1 ≤ R.c then s' else s' + 1) else ρ i
            have hagree : ∀ e : RLin, (∀ x ∈ e.vs, x < vNew) → e.eval ρ' = e.eval ρ := fun e he => RLin.eval_agree ρ' ρ e fun x hx => by have := he x hx; simp [ρ', show x ≠ vNew by omega]
            have hlbNewV : ∀ x ∈ lbNew.vs, x < vNew := by
              unfold lbNew rateLbNew; split
              · split <;> exact hokV
              · split <;> (intro _ hx; cases hx)
            have hlbV' : ∀ (i : Nat) (lb : RLin), (lbs ++ [lbNew])[i]? = some lb → ∀ x ∈ lb.vs, x < (lbs ++ [lbNew]).length := by
              intro i lb hi x hx; rw [List.length_append, List.length_singleton]; by_cases hlt : i < lbs.length
              · rw [List.getElem?_append_left hlt] at hi; exact Nat.lt_succ_of_lt (hlbV i lb hi x hx)
              · rw [List.getElem?_append_right (Nat.le_of_not_lt hlt)] at hi; cases hidx : i - lbs.length with | zero => rw [hidx] at hi; simp at hi; subst hi; exact Nat.lt_succ_of_lt (hlbNewV x hx) | succ _ => rw [hidx] at hi; simp at hi
            have henvV' : ∀ (i : Nat) (r : RLin) j, (some (xExpr, 0) :: env)[i]? = some (some (r, j)) → ∀ x ∈ r.vs, x < (lbs ++ [lbNew]).length := by
              intro i r j hi x hx; rw [List.length_append, List.length_singleton]; cases i with | zero => cases hi; unfold xExpr rateXExpr at hx; split at hx <;> (simp [RLin.var] at hx; omega) | succ i => exact Nat.lt_succ_of_lt (henvV i r j hi x hx)
            have hlb' : LbsOk (lbs ++ [lbNew]) ρ' := fun i lb hi => by
              by_cases hlt : i < lbs.length
              · rw [List.getElem?_append_left hlt] at hi; rw [hagree lb (hlbV i lb hi)]; simp only [ρ', show i ≠ vNew by omega, ↓reduceIte]; exact hlb i lb hi
              · rw [List.getElem?_append_right (Nat.le_of_not_lt hlt)] at hi; cases hidx : i - lbs.length with
                | zero =>
                  rw [hidx] at hi; simp at hi; subst hi; rw [show i = vNew by omega]; simp only [ρ', ↓reduceIte]; unfold lbNew rateLbNew
                  by_cases hsg : pol = .sumGuard
                  · subst hsg; simp only [BEq.refl, ↓reduceIte]; simp only [gGuard, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hgd
                    by_cases hrc : 1 ≤ R.c
                    · have hag := hagree R.pred hokV; simp only [ρ', hrc, ↓reduceIte] at hag ⊢; rw [hag]
                      have hpe : R.pred.eval ρ = R.eval ρ - 1 := by cases R with | mk c vs => simp [RLin.pred, RLin.eval] at hrc ⊢; omega
                      rw [hpe, hr']; rcases hgd with h0 | hle; omega; omega
                    · have hag := hagree R hokV; simp only [ρ', hrc, ↓reduceIte] at hag ⊢; rw [hag, hr']; rcases hgd with h0 | hle; omega; omega
                  · have hsgB : (pol == .sumGuard) = false := beq_false_of_ne hsg; simp only [hsgB, Bool.false_eq_true, ↓reduceIte]
                    by_cases hrc : 1 ≤ R.c <;> simp [hrc, RLin.const, RLin.eval]
                | succ _ => rw [hidx] at hi; simp at hi
            have henv' : ∀ (i : Nat) (r : RLin) j, (some (xExpr, 0) :: env)[i]? = some (some (r, j)) → push Γ (some (C (s' + 1) 0)) i (C (r.eval ρ') j) := by
              intro i r j hi; cases i with
              | zero => cases hi; unfold xExpr rateXExpr; by_cases hrc : 1 ≤ R.c <;> simp [push, hrc, RLin.var, RLin.eval, ρ', Nat.add_comm]
              | succ i => rw [push, hagree r (henvV i r j hi)]; exact henv i r j hi
            simpa [RLin.const, RLin.eval, C] using ih (lbs ++ [lbNew]) (some (xExpr, 0) :: env) body (RLin.const 0, 0) hokS hlbV' henvV' ρ' _ hlb' henv'
        | succ k' =>
          cases hka : evalGArg pol lbs R 0 env body with | none => simp [hka, isSymEq] at hokK | some av => cases av with | quiet | fixed _ _ => simp [hka, isSymEq] at hokK | sym p m => cases p with | succ _ => simp [hka, isSymEq] at hokK | zero =>
            simp only [hka, isSymEq, beq_iff_eq] at hokK; subst m
            have harg := evalGArg_sound hka ρ hlb s (k' + 1) (by omega) hRpos (hr' ▸ hgd) (push Γ (some (C s (k' + 1)))) rfl (fun i r j hi => by simpa [push, Nat.zero_add, Nat.add_comm 1 i] using henv i r j hi)
            simpa [GArgVal.mark, beq_false_of_ne (by omega : R.eval ρ ≠ 0), hr'] using harg
      · exact ihr ht
  | app f a =>
    simp only [evalG] at h; cases hf : evalG pol fuel lbs env f with | none => simp [hf] at h | some pf =>
      have mf := ih lbs env f pf hf hlbV henvV ρ Γ hlb henv; simp only [hf] at h; split at h
      · rename_i hz; cases Option.some.inj h; simp only [Bool.and_eq_true, beq_iff_eq] at hz; rw [hz.1, hz.2] at mf; simpa [RLin.const, RLin.eval, C] using gIgnore (by simpa [RLin.const, RLin.eval, C] using mf)
      · cases hkf : pf.2 with | succ _ => simp [hkf] at h; subst h; rw [hkf] at mf; exact gPeel mf | zero =>
        simp only [hkf] at h; rw [hkf] at mf; split at h <;> try (cases h; done)
        rename_i hrf1; have hrfpos : 1 ≤ pf.1.eval ρ := by have := leRate_sound (by simpa using hrf1) ρ hlb; simpa [RLin.const, RLin.eval] using this
        obtain ⟨rf', hrf'⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : pf.1.eval ρ ≠ 0); have mf' : GM pol Γ f (C (rf' + 1) 0) := by rwa [hrf'] at mf
        cases ha : evalG pol fuel lbs env a with | none => simp [ha] at h | some pa =>
          have ma := ih lbs env a pa ha hlbV henvV ρ Γ hlb henv; simp only [ha] at h; split at h
          · rename_i hza; cases Option.some.inj h; simp only [Bool.and_eq_true, beq_iff_eq] at hza; rw [hza.1, hza.2] at ma
            have hg0 : gGuard pol (rf' + 1) 0 0 = true := by cases pol <;> simp [gGuard]
            have hd0 : gDrop pol (rf' + 1) 0 0 = 1 := by cases pol <;> simp [gDrop]
            simpa [RLin.const, RLin.eval, C, hd0] using gCall mf' (by simpa [RLin.const, RLin.eval, C] using ma) hg0
          · split at h <;> try (cases h; done)
            rename_i hgdB
            have hgd : gGuard pol (rf' + 1) (pa.1.eval ρ) pa.2 = true := by
              have hgdT : gGuardSym pol lbs pf.1 pa.1 pa.2 = true := by simpa using hgdB
              cases pol with
              | plain => rfl
              | sumGuard =>
                simp only [gGuardSym, Bool.or_eq_true, beq_iff_eq] at hgdT; simp only [gGuard, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq]
                rcases hgdT with h0 | hle
                · left; rw [h0]; rfl
                · right; have := leRate_sound hle ρ hlb; rw [RLin.eval_addConst, hrf'] at this; omega
              | midClamp =>
                simp only [gGuardSym, Bool.or_eq_true, beq_iff_eq] at hgdT; simp only [gGuard, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq]
                rcases hgdT with ((h0 | h1) | h2) | h3
                · exact Or.inl (Or.inl (Or.inl h0))
                · exact Or.inl (Or.inl (Or.inr (by rw [h1]; rfl)))
                · exact Or.inl (Or.inr (by have := leRate_sound h2 ρ hlb; rw [hrf', RLin.eval_const] at this; omega))
                · exact Or.inr (by have := leRate_sound h3 ρ hlb; rw [RLin.eval_const] at this; omega)
            have hcall := gCall mf' ma hgd; split at h
            · rename_i hka0; cases Option.some.inj h; have hka := (beq_iff_eq ..).mp hka0
              rw [show gDrop pol (rf' + 1) (pa.1.eval ρ) pa.2 = 1 by rw [hka]; cases pol <;> simp [gDrop]] at hcall
              simpa [RLin.const, RLin.eval, C] using hcall
            · split at h
              · rename_i hka0 hgt; have hka_pos : 0 < pa.2 := (by have : pa.2 ≠ 0 := fun e => hka0 ((beq_iff_eq ..).mpr e); omega); have hrf_gt : pa.2 + 1 ≤ rf' + 1 := (by have := leRate_sound hgt ρ hlb; rw [hrf', RLin.eval_const] at this; omega)
                cases pol with
                | plain | sumGuard => cases Option.some.inj h; unfold gDrop at hcall; simp only [show ¬ (rf' + 1 ≤ pa.2) by omega, ↓reduceIte] at hcall; simpa [RLin.const, RLin.eval, C] using hcall
                | midClamp =>
                  dsimp only at h; split at h
                  · rename_i hra1; cases Option.some.inj h; have hra_pos : 0 < pa.1.eval ρ := by have := leRate_sound hra1 ρ hlb; rw [RLin.eval_const] at this; omega
                    unfold gDrop at hcall; simp only [show ¬ (rf' + 1 ≤ pa.2) by omega, ↓reduceIte] at hcall; simpa [decide_eq_true hka_pos, decide_eq_true hra_pos] using hcall
                  · split at h <;> try (cases h; done)
                    rename_i _ hra0; cases Option.some.inj h; have hz := (beq_iff_eq ..).mp hra0; unfold gDrop at hcall; simp only [show ¬ (rf' + 1 ≤ pa.2) by omega, ↓reduceIte, hz] at hcall; simpa [RLin.const, RLin.eval, C] using hcall
              · split at h
                · rename_i hmc1; cases Option.some.inj h; simp only [Bool.and_eq_true, beq_iff_eq] at hmc1; obtain ⟨⟨hpol, hka1⟩, hra1⟩ := hmc1; subst hpol
                  have hra_pos : 0 < pa.1.eval ρ := by have := leRate_sound hra1 ρ hlb; rw [RLin.eval_const] at this; omega
                  unfold gDrop at hcall; rw [hka1] at hcall; by_cases hle : rf' + 1 ≤ 1
                  · simp only [hle, ↓reduceIte] at hcall; simpa [show 1 - (rf' + 1) = 0 by omega] using hcall
                  · simp only [hle, ↓reduceIte, decide_eq_true hra_pos, show (1 > 0) = True by decide, decide_true, Bool.true_and] at hcall; exact hcall
                · cases hpf : pf.1 with | mk c vs => cases vs with | cons _ _ => simp [hpf] at h | nil =>
                  simp only [hpf] at h; split at h <;> try (cases h; done)
                  rename_i hcle; cases Option.some.inj h; have hceq : rf' + 1 = c := by rw [← Nat.succ_eq_add_one, ← hrf', hpf]; simp [RLin.eval]
                  unfold gDrop at hcall; simp only [hceq, hcle, ↓reduceIte] at hcall; exact hcall
theorem gStripExtra {pol Γ t u n} (h : stripExtra n t = some u) (hu : GM pol Γ u 1) : GM pol Γ t 1 := by
  induction n generalizing t with | zero => cases h; exact hu | succ _ ih => cases t with | app _ _ => exact gIgnore (ih h) | _ => cases h
def verifyG (t : Term) (pre : List Path) (lams extra : Nat) (pol : Policy) : Option (PLift (¬ HasNormalForm t)) := do
  let ⟨v, hw⟩ ← walk t pre
  match hl : stripLams lams v with | none => none | some u => match he : stripExtra extra u with
    | none => none
    | some w =>
      if hg : evalG pol 32 [] [] w = some (RLin.const 0, 0) then
        have hw1 : GM pol initial w 1 := by simpa [RLin.const, RLin.eval, C] using evalG_sound 32 [] [] w (RLin.const 0, 0) hg (fun _ _ h => by simp at h) (fun _ _ _ h => by simp at h) (fun _ => 0) initial (fun _ _ h => by simp at h) (fun _ _ _ h => by simp at h)
        return ⟨backwards hw (stripLams_bad hl (noNormalForm (gSafe pol) (gStripExtra he hw1)))⟩
      else none
def verifiedG (n : Nat) (pre : List Path) (lams extra : Nat) (pol : Policy) : Option (PLift (∃ t, readLid n = some t ∧ ¬ HasNormalForm t)) := do
  match dec : readLid n with | none => none | some t => let ⟨h⟩ ← verifyG t pre lams extra pol; return ⟨t, dec, h⟩

-- ============================================================================
-- Parsers, `verifyCounterTerm` (for `BlcVerify.lean` `BC`), `checkLine`, `audit`
-- ============================================================================
def parseCExpr (s : String) : Option CExpr := match s.toList with | 'c' :: cs => (String.ofList cs).toNat?.map .c | 's' :: cs => (String.ofList cs).toNat?.map .s | _ => none
def parseArg (s : String) : Option (Option (Nat × CExpr)) := if s == "-" then some none else match s.splitOn ":" with | [qs, ks] => do return some (← qs.toNat?, ← parseCExpr ks) | _ => none
def parseCRule (s : String) : Option CRule := match s.splitOn "," with | [qfs, kfs, as, qbs, kbs] => do return ⟨← qfs.toNat?, ← parseCExpr kfs, ← parseArg as, ← qbs.toNat?, ← parseCExpr kbs⟩ | _ => none
def parseCRules (s : String) : Option (List CRule) := if s == "-" then some [] else (s.splitOn ";").mapM parseCRule
def parsePolicy : String → Option Policy | "plain" => some .plain | "sum" => some .sumGuard | "mid" => some .midClamp | _ => none
/-- Term-level entry point reusable directly by `BlcVerify.lean` for tag `BC`. -/
def verifyCounterTerm (t : Term) (args : List String) : Option (PLift (¬ HasNormalForm t)) := match args with
  | ["P", pre, ls, es, "max"] => do verifyPMax t (← parseSteps pre) (← ls.toNat?) (← es.toNat?) | ["P", pre, ls, es, qs, rs] => do verifyP t (← parseSteps pre) (← ls.toNat?) (← es.toNat?) (← qs.toNat?) (← parseCRules rs)
  | ["G", pre, ls, es, ps] => do verifyG t (← parseSteps pre) (← ls.toNat?) (← es.toNat?) (← parsePolicy ps) | _ => none
/-- Verify `P <lid> <pre|-> <lams> <extra> (<Q> <rules> | max)` or `G <lid> <pre|-> <lams> <extra> <plain|sum|mid>`. -/
def checkLine (line : String) : Option {n : Nat // ∃ t, readLid n = some t ∧ ¬ HasNormalForm t} := do
  match line.trimAscii.toString.splitOn " " with
  | tag :: ns :: rest =>
    let n ← ns.toNat?
    match dec : readLid n with | none => none | some t => let ⟨h⟩ ← verifyCounterTerm t (tag :: rest); return ⟨n, t, dec, h⟩
  | _ => none

#guard (checkLine "G 25618473 - 0 0 sum").isSome
#guard (checkLine "G 57957561 - 0 0 mid").isSome
#guard (checkLine "P 48622065 r 0 0 max").isSome
#guard (checkLine "P 64829493 - 0 0 max").isSome
#guard (checkLine "P 84157737 r,r0,r,r 1 0 6 1,c0,0:c0,1,c0;1,c0,-,1,c0;0,c0,1:c0,1,c0;2,s1,-,2,s0;4,s1,-,4,s0;2,c0,2:c0,3,c0;2,c0,2:c1,3,c1;2,c0,2:c2,3,c2;2,c0,1:c0,4,c0;2,c0,4:c0,4,c0;2,c0,4:c1,5,c0;3,c0,3:c1,1,c0;3,c1,2:c0,4,c0;3,c1,3:c2,4,c0;3,c1,4:c0,1,c0;3,c1,1:c0,1,c0;3,c1,2:s1,2,s0;3,c2,3:c1,4,c0;3,c2,2:s1,2,s0;4,c0,1:c0,1,c0;4,c0,2:c0,4,c0;4,c0,4:c0,1,c0;4,c0,3:c1,1,c0;4,c0,5:c0,1,c0;4,c0,2:s1,2,s0;4,c0,4:s1,4,s0;5,c0,1:c0,1,c0;5,c0,4:c0,1,c0").isSome
#guard (checkLine "G 21185 - 0 0 sum").isNone
#guard (checkLine "G 21185 - 0 0 mid").isNone
#guard (checkLine "G 0 - 0 0 plain").isNone
#guard (checkLine "P 21185 - 0 0 max").isNone
#guard (checkLine "P 0 - 0 0 max").isNone
def audit (stream : IO.FS.Stream) (expected : Nat) : IO Unit := do
  let mut seen : Std.HashMap Nat Unit := {}
  let mut count := 0
  repeat
    let line ← stream.getLine
    if line.isEmpty then break
    if line.trimAscii.isEmpty then continue
    count := count + 1
    let some ⟨lid, _⟩ := checkLine line | throw (IO.userError s!"Counter-mark certificate rejected at line {count}")
    if seen.contains lid then throw (IO.userError s!"Duplicate counter-mark LID {lid} at line {count}")
    unless count ≤ expected do throw (IO.userError s!"Counter-mark count exceeded {expected} at line {count}"); seen := seen.insert lid ()
  unless count == expected do throw (IO.userError s!"Expected {expected} counter-mark certs, read {count}"); IO.println s!"Verified {count} counter-mark divergences"

end Limb.Theory.CounterMarks
