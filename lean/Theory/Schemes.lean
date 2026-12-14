import Recurrence
import Height

/-!
Parametric divergence scheme verifier for term families `P[w]`.
Free De Bruijn variable `0` in `P` denotes the parameter `w` (which may itself
reference outer variables); reduction steps are verified symbolically on `P`
before instantiation.

- `R` (recurrence): `P` produces `P[b]` strictly under a rigid required position.
- `H` (head): `P` takes a head step and reaches `P[b]` along the left spine.
In both cases `b` may reference the parameter and local binders; soundness
quantifies over all `w` without requiring a finite orbit for `b`.
-/
namespace Limb.Theory.Schemes
open Limb.Trap Limb.Trap.Term Limb.Verify Limb.Recurrence

theorem betaSub (p : Beta t u) (d : Nat) (w : Term) :
    Beta (subst d w t) (subst d w u) := by
  induction p generalizing d w with
  | root =>
    rw [sub_sub _ _ _ (Nat.zero_le d)]
    exact .root
  | body _ ih => exact .body (ih _ _)
  | left _ ih => exact .left (ih _ _)
  | right _ ih => exact .right (ih _ _)

theorem stepsSub (p : Steps t u) (d : Nat) (w : Term) :
    Steps (subst d w t) (subst d w u) := by
  induction p with
  | refl => exact .refl
  | next h _ ih => exact .next (betaSub h d w) ih

theorem headSub (p : Limb.Height.Head t u) (d : Nat) (w : Term) :
    Limb.Height.Head (subst d w t) (subst d w u) := by
  induction p with
  | root =>
    rw [sub_sub _ _ _ (Nat.zero_le d)]
    exact .root
  | left _ ih => exact .left ih

def inScope (d : Nat) : Term → Bool
  | var i => decide (i < d)
  | lam b => inScope (d + 1) b
  | app f a => inScope d f && inScope d a

theorem stable (h : inScope d t = true) (le : d ≤ j) (w : Term) : subst j w t = t := by
  induction t generalizing d j w with
  | var i =>
    have lt : i < d := of_decide_eq_true h
    simp [subst, Nat.lt_of_lt_of_le lt le]
  | lam _ ih => exact congrArg lam (ih (d := d + 1) h (Nat.succ_le_succ le) _)
  | app _ _ il ir =>
    obtain ⟨hl, hr⟩ := Bool.and_eq_true_iff.mp h
    exact app_eq (il hl le _) (ir hr le _)

/-- When `P` has only free variable `0`, substituting at depth `d` pushes
entirely into the new argument `b` without capturing outer binders. -/
theorem composeSub (h : inScope 1 P = true) (d : Nat) (w b : Term) :
    subst d w (subst 0 b P) = subst 0 (subst d w b) P := by
  rw [sub_sub _ _ _ (Nat.zero_le d), stable h (Nat.succ_le_succ (Nat.zero_le d))]

/-- The head of a required application must remain a variable after
instantiating the parameter; locally bound variables remain admissible. -/
def neutral (symbolic : Bool) (d : Nat) (t : Term) :
    Option (PLift (Limb.Recurrence.Neutral t ∧
      (symbolic = true → ∀ w, Limb.Recurrence.Neutral (subst d w t)))) :=
  match t with
  | var i =>
    if h : symbolic = true → i ≠ d then
      some ⟨.var, by
        intro s w
        simp only [subst, ite_eq_right (h s)]
        split <;> exact .var⟩
    else none
  | lam _ => none
  | app f _ => do
    let h ← neutral symbolic d f
    return ⟨.ap h.down.1, fun s w => .ap (h.down.2 s w)⟩

structure Focus (symbolic : Bool) (d : Nat) (t : Term) (k : Nat) where
  node : Term
  depth : Nat
  raw : Needs node k t
  allArgs : symbolic = true → ∀ w, ∃ z, Needs (subst depth z node) k (subst d w t)

def focus (symbolic : Bool) (d : Nat) (t : Term) (path : Path) :
    Option (Focus symbolic d t path.length) :=
  match path, t with
  | [], t => some ⟨t, d, .here, fun _ w => ⟨w, .here⟩⟩
  | false :: p, lam b => do
    let h ← focus symbolic (d + 1) b p
    return ⟨h.node, h.depth, .under h.raw, by
      intro s w
      obtain ⟨z, hz⟩ := h.allArgs s (lift 0 w)
      exact ⟨z, .under hz⟩⟩
  | bit :: p, app f a => do
    let n ← neutral symbolic d f
    if bit then
      let h ← focus symbolic d a p
      return ⟨h.node, h.depth, .arg n.down.1 h.raw, by
        intro s w
        obtain ⟨z, hz⟩ := h.allArgs s w
        exact ⟨z, .arg (n.down.2 s w) hz⟩⟩
    else
      let h ← focus symbolic d f p
      return ⟨h.node, h.depth, .funPart n.down.1 h.raw, by
        intro s w
        obtain ⟨z, hz⟩ := h.allArgs s w
        exact ⟨z, .funPart (n.down.2 s w) hz⟩⟩
  | _, _ => none

/-- Left-spine projection without descending under lambdas. -/
inductive Spine : Term → Term → Prop where
  | here : Spine t t
  | left : Spine t f → Spine t (app f a)

theorem Spine.project (h : Spine t u) (s : Limb.Height.Stops u n) :
    ∃ k, k ≤ n ∧ Limb.Height.Stops t k := by
  induction h generalizing n with
  | here => exact ⟨_, Nat.le_refl _, s⟩
  | left _ ih =>
    obtain ⟨j, le, a⟩ := Limb.Height.project s rfl
    obtain ⟨k, le', b⟩ := ih a
    exact ⟨k, Nat.le_trans le' le, b⟩

theorem Spine.sub (h : Spine t u) (w : Term) :
    Spine (subst 0 w t) (subst 0 w u) := by
  induction h with
  | here => exact .here
  | left _ ih => exact .left ih

def spine (t : Term) (p : Path) : Option {u : Term // Spine u t} :=
  match p, t with
  | [], t => some ⟨t, .here⟩
  | false :: q, app f _ => do
    let ⟨u, h⟩ ← spine f q
    return ⟨u, .left h⟩
  | _, _ => none

def headStep (t : Term) (p : Path) : Option {u : Term // Limb.Height.Head t u} :=
  match p, t with
  | [], app (lam b) a => some ⟨subst 0 a b, .root⟩
  | false :: q, app f a => do
    let ⟨u, h⟩ ← headStep f q
    return ⟨app u a, .left h⟩
  | _, _ => none

/-- Cost measure: normal-form size for `R`, head-step budget for `H`. -/
def Cost (head : Bool) (t : Term) (n : Nat) : Prop :=
  if head then Limb.Height.Stops t n else ∃ v, Steps t v ∧ Normal v ∧ size v = n

def Decreases (head : Bool) (P Q : Term) : Prop :=
  ∀ a n, Cost head (subst 0 a P) n →
    ∃ b k, k < n ∧ Cost head (subst 0 b Q) k

theorem Decreases.trans (p : Decreases h P Q) (q : Decreases h Q R) :
    Decreases h P R := by
  intro a n c
  obtain ⟨b, j, lt, d⟩ := p a n c
  obtain ⟨z, k, lt', e⟩ := q b j d
  exact ⟨z, k, Nat.lt_trans lt' lt, e⟩

theorem Decreases.endless (cycle : Decreases h P P) (a : Term) (n : Nat) :
    ¬ Cost h (subst 0 a P) n := by
  induction n using Nat.strongRecOn generalizing a with
  | ind n ih =>
    intro c
    obtain ⟨b, k, lt, d⟩ := cycle a n c
    exact ih k lt b d

theorem byHead (scope : inScope 1 Q = true) (h : Limb.Height.Head P u)
    (p : Steps u v) (s : Spine (subst 0 b Q) v) : Decreases true P Q := by
  intro w n c
  change Limb.Height.Stops _ _ at c
  obtain ⟨j, lt, a⟩ := c.tail (headSub h 0 w)
  obtain ⟨k, le, z⟩ := a.mono (stepsSub p 0 w)
  obtain ⟨i, le', t⟩ := (s.sub w).project z
  rw [composeSub scope] at t
  exact ⟨_, i, Nat.lt_of_le_of_lt (Nat.le_trans le' le) lt, t⟩

theorem bySize (scope : inScope 1 Q = true) (p : Steps P v) (pos : k > 0)
    (sel : Focus true 0 v k) (eq : sel.node = subst 0 b Q) : Decreases false P Q := by
  rintro w n ⟨x, q, nf, rfl⟩
  obtain ⟨_, s, e⟩ := confluence (stepsSub p 0 w) q
  obtain rfl := Limb.Recurrence.same e nf
  obtain ⟨z, h⟩ := sel.allArgs rfl w
  rw [eq, composeSub scope] at h
  obtain ⟨y, r, normal, le⟩ := Limb.Recurrence.project h s nf
  exact ⟨_, size y, by omega, y, r, normal, rfl⟩

structure Phase where
  pattern : Term
  paths : List Path
  pos : Path
  arg : Term

def phase (head : Bool) (m : Phase) (Q : Term) :
    Option (PLift (Decreases head m.pattern Q)) :=
  if scope : inScope 1 Q = true then
    if Limb.Height.uses 0 Q == 0 then none else
    match head with
    | true => do
      guard (inScope 1 m.arg)
      let p :: ps := m.paths | none
      let ⟨u, h⟩ ← headStep m.pattern p
      let ⟨v, q⟩ ← walk u ps
      let ⟨t, s⟩ ← spine v m.pos
      if eq : t = subst 0 m.arg Q then
        return ⟨byHead scope h q (eq ▸ s)⟩
      else none
    | false => do
      let ⟨v, p⟩ ← walk m.pattern m.paths
      let sel ← focus true 0 v m.pos
      guard (inScope (sel.depth + 1) m.arg)
      if pos : m.pos.length > 0 then
        if eq : sel.node = subst 0 m.arg Q then
          return ⟨bySize scope p pos sel eq⟩
        else none
      else none
  else none

def chain (head : Bool) (m : Phase) (endPattern : Term) :
    List Phase → Option (PLift (Decreases head m.pattern endPattern))
  | [] => phase head m endPattern
  | next :: rest => do
    let p ← phase head m next.pattern
    let q ← chain head next endPattern rest
    return ⟨p.down.trans q.down⟩

theorem initialCost (head : Bool) (nf : HasNormalForm t) (s : Spine b t)
    (eq : head = false → b = t) : ∃ n, Cost head b n := by
  cases head with
  | false =>
    rw [eq rfl]
    obtain ⟨v, p, h⟩ := nf
    exact ⟨size v, v, p, h, rfl⟩
  | true =>
    obtain ⟨_, a⟩ := Limb.Height.standard nf
    obtain ⟨j, _, z⟩ := s.project a
    exact ⟨j, z⟩

/-- Once a cycle back to the initial pattern is verified, divergence holds
simultaneously for every term instantiating the parameter. -/
theorem family (cycle : Decreases head P P) (a : Term) :
    ¬ HasNormalForm (subst 0 a P) := by
  intro nf
  obtain ⟨n, c⟩ := initialCost head nf .here (fun _ => rfl)
  exact cycle.endless a n c

theorem reject (cycle : Decreases head P P) (sel : Needs t k v)
    (s : Spine b t) (eq : head = false → b = t)
    (inst : b = subst 0 w P) : ¬ HasNormalForm v := by
  rintro ⟨x, p, nf⟩
  obtain ⟨y, q, h, _⟩ := Limb.Recurrence.project sel p nf
  obtain ⟨n, c⟩ := initialCost head ⟨y, q, h⟩ s eq
  exact cycle.endless w n (inst ▸ c)

/-- Extended decoder falling back to depth 512 when census depth 64 is exceeded. -/
def readLid (n : Nat) : Option Term :=
  match decode n with
  | some t => some t
  | none => do
    let (t, r) ← readTerm 512 n 0 false 0
    guard (r == 0)
    return t

theorem compatible (h : decode n = some t) : readLid n = some t := by
  rw [readLid, h]

def verified (n : Nat) (head : Bool) (pre : List Path) (required left : Path)
    (w : Term) (m : Phase) (rest : List Phase) :
    Option (PLift ((∃ t, readLid n = some t ∧ ¬ HasNormalForm t) ∧
      ∀ a, ¬ HasNormalForm (subst 0 a m.pattern))) := do
  match dec : readLid n with
  | none => none
  | some t =>
    let ⟨v, p⟩ ← walk t pre
    let sel ← focus false 0 v required
    guard (inScope sel.depth w)
    guard (head || left.isEmpty)
    let ⟨b, s⟩ ← spine sel.node left
    if eq : head = false → b = sel.node then
      if inst : b = subst 0 w m.pattern then
        let cycle ← chain head m m.pattern rest
        return ⟨⟨⟨t, dec, backwards p (reject cycle.down sel.raw s eq inst)⟩,
          family cycle.down⟩⟩
      else none
    else none

/-- Local parallel substitution environment for `m`-hole parametric schemes. -/
abbrev EnvT := Nat → Term

def pushT (x : Term) (ρ : EnvT) : EnvT
  | 0 => x
  | i + 1 => ρ i

def up (ρ : EnvT) : EnvT := pushT (var 0) (lift 0 ∘ ρ)

def ups : Nat → EnvT → EnvT
  | 0, ρ => ρ
  | d + 1, ρ => up (ups d ρ)

def plug (ρ : EnvT) : Term → Term
  | var i => ρ i
  | lam b => lam (plug (up ρ) b)
  | app f a => app (plug ρ f) (plug ρ a)

theorem ups_lt (d : Nat) (ρ : EnvT) (i : Nat) (h : i < d) : ups d ρ i = var i := by
  induction d generalizing i with
  | zero => contradiction
  | succ d ih =>
    cases i with
    | zero => rfl
    | succ j =>
      simp only [ups, up, pushT, Function.comp]
      rw [ih j (Nat.lt_of_succ_lt_succ h)]
      rfl

theorem plug_lift (t : Term) (k : Nat) (σ τ : EnvT)
    (h : ∀ i, σ (bump k i) = lift k (τ i)) : plug σ (lift k t) = lift k (plug τ t) := by
  induction t generalizing k σ τ with
  | var i => exact h i
  | lam _ ih =>
    simp only [lift, plug]
    refine congrArg lam (ih (k + 1) (up σ) (up τ) ?_)
    intro i
    cases i with
    | zero =>
      simp only [bump, ite_eq_left (Nat.zero_lt_succ k), up, pushT, lift]
    | succ j =>
      rw [bump_succ]
      simp only [up, pushT, Function.comp, h j]
      exact lift_lift (τ j) (Nat.zero_le k)
  | app _ _ il ir => simp only [lift, plug, il k σ τ h, ir k σ τ h]

theorem plug_subst (t : Term) (k : Nat) (a : Term) (σ τ : EnvT)
    (hlt : ∀ i, i < k → σ i = τ i)
    (heq : plug σ a = τ k)
    (hgt : ∀ i, k < i → σ (i - 1) = τ i) : plug σ (subst k a t) = plug τ t := by
  induction t generalizing k a σ τ with
  | var i =>
    simp only [subst]
    rcases Nat.lt_trichotomy i k with lt | rfl | gt
    · rw [ite_eq_left lt]; exact hlt i lt
    · rw [ite_eq_right (Nat.lt_irrefl i), ite_eq_left rfl]; exact heq
    · rw [ite_eq_right (Nat.not_lt_of_ge (Nat.le_of_lt gt)),
          ite_eq_right (Ne.symm (Nat.ne_of_lt gt))]
      exact hgt i gt
  | lam _ ih =>
    simp only [subst, plug]
    refine congrArg lam (ih (k + 1) (lift 0 a) (up σ) (up τ) ?_ ?_ ?_)
    · intro i hi
      cases i with
      | zero => rfl
      | succ j =>
        simp only [up, pushT, Function.comp]
        rw [hlt j (Nat.lt_of_succ_lt_succ hi)]
    · rw [plug_lift a 0 (up σ) σ (fun _ => rfl), heq]; rfl
    · intro i hi
      cases i with
      | zero => exact False.elim (Nat.not_lt_zero _ hi)
      | succ j =>
        have hltj : k < j := Nat.lt_of_succ_lt_succ hi
        cases j with
        | zero => exact False.elim (Nat.not_lt_zero _ hltj)
        | succ m =>
          simp only [Nat.add_sub_cancel, up, pushT, Function.comp]
          exact congrArg (lift 0) (hgt (m + 1) hltj)
  | app _ _ il ir => simp only [subst, plug, il k a σ τ hlt heq hgt, ir k a σ τ hlt heq hgt]

theorem substPlug (t : Term) (d : Nat) (a : Term) (ρ : EnvT) :
    subst d a (plug ρ t) = plug (subst d a ∘ ρ) t := by
  induction t generalizing d a ρ with
  | var _ => rfl
  | lam _ ih =>
    have eq : subst (d + 1) (lift 0 a) ∘ up ρ = up (subst d a ∘ ρ) := by
      funext i
      cases i with
      | zero => rfl
      | succ i => exact (lift_sub_lo (ρ i) a (Nat.zero_le d)).symm
    rw [plug, subst, ih, eq, plug]
  | app _ _ il ir => rw [plug, subst, il, ir, plug]

theorem enterPlug (a b : Term) (ρ : EnvT) :
    subst 0 a (plug (up ρ) b) = plug (pushT a ρ) b := by
  rw [substPlug]
  have eq : subst 0 a ∘ up ρ = pushT a ρ := by
    funext i
    cases i with
    | zero => rfl
    | succ i => exact sub_lift (ρ i) a 0
  rw [eq]

theorem betaPlug (p : Beta t u) (ρ : EnvT) : Beta (plug ρ t) (plug ρ u) := by
  induction p generalizing ρ with
  | @root b a =>
    simp only [plug]
    have h : plug ρ (subst 0 a b) = subst 0 (plug ρ a) (plug (up ρ) b) := by
      rw [enterPlug]
      exact plug_subst b 0 a ρ (pushT (plug ρ a) ρ)
        (fun _ h => False.elim (Nat.not_lt_zero _ h)) rfl
        (fun i hi => by cases i with | zero => contradiction | succ j => rfl)
    rw [h]
    exact .root
  | body _ ih => exact .body (ih _)
  | left _ ih => exact .left (ih _)
  | right _ ih => exact .right (ih _)

theorem stepsPlug (p : Steps t u) (ρ : EnvT) : Steps (plug ρ t) (plug ρ u) := by
  induction p with
  | refl => exact .refl
  | next h _ ih => exact .next (betaPlug h ρ) ih

theorem headPlug (p : Limb.Height.Head t u) (ρ : EnvT) :
    Limb.Height.Head (plug ρ t) (plug ρ u) := by
  induction p with
  | @root b a =>
    simp only [plug]
    have h : plug ρ (subst 0 a b) = subst 0 (plug ρ a) (plug (up ρ) b) := by
      rw [enterPlug]
      exact plug_subst b 0 a ρ (pushT (plug ρ a) ρ)
        (fun _ h => False.elim (Nat.not_lt_zero _ h)) rfl
        (fun i hi => by cases i with | zero => contradiction | succ j => rfl)
    rw [h]
    exact .root
  | left _ ih => exact .left ih

theorem plugComp (t : Term) (ρ σ : EnvT) : plug ρ (plug σ t) = plug (plug ρ ∘ σ) t := by
  induction t generalizing ρ σ with
  | var _ => rfl
  | lam _ ih =>
    simp only [plug]
    rw [ih]
    have eq : plug (up ρ) ∘ up σ = up (plug ρ ∘ σ) := by
      funext i
      cases i with
      | zero => rfl
      | succ j => exact plug_lift (σ j) 0 (up ρ) ρ (fun _ => rfl)
    rw [eq]
  | app _ _ il ir => simp only [plug, il, ir]

theorem plugCongr (h : inScope d t = true) (eq : ∀ i, i < d → σ i = τ i) :
    plug σ t = plug τ t := by
  induction t generalizing d σ τ with
  | var i => exact eq i (of_decide_eq_true h)
  | lam _ ih =>
    simp only [plug]
    refine congrArg lam (ih (d := d + 1) h ?_)
    intro i hi
    cases i with
    | zero => rfl
    | succ j => exact congrArg (lift 0) (eq j (Nat.lt_of_succ_lt_succ hi))
  | app _ _ il ir =>
    obtain ⟨hl, hr⟩ := Bool.and_eq_true_iff.mp h
    simp only [plug, il hl eq, ir hr eq]

def envOf (args : List Term) (i : Nat) : Term :=
  args.getD i (var i)

theorem composePlug (h : inScope m Q = true) (hlen : bs.length = m) (ρ : EnvT) :
    plug ρ (plug (envOf bs) Q) = plug (envOf (bs.map (plug ρ))) Q := by
  rw [plugComp]
  apply plugCongr h
  intro i hi
  have lt : i < bs.length := hlen ▸ hi
  have ltm : i < (bs.map (plug ρ)).length := by simpa using lt
  simp only [Function.comp, envOf, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem lt, List.getElem?_eq_getElem ltm, Option.getD_some,
    List.getElem_map]

theorem Spine.plug (h : Spine t u) (ρ : EnvT) : Spine (Limb.Theory.Schemes.plug ρ t) (Limb.Theory.Schemes.plug ρ u) := by
  induction h with
  | here => exact .here
  | left _ ih => exact .left ih

def neutralM (d : Nat) (t : Term) :
    Option (PLift (Limb.Recurrence.Neutral t ∧
      ∀ ρ : EnvT, Limb.Recurrence.Neutral (plug (ups d ρ) t))) :=
  match t with
  | var i =>
    if h : i < d then
      some ⟨.var, fun ρ => by rw [plug, ups_lt d ρ i h]; exact .var⟩
    else none
  | lam _ => none
  | app f _ => do
    let h ← neutralM d f
    return ⟨.ap h.down.1, fun ρ => .ap (h.down.2 ρ)⟩

structure FocusM (d : Nat) (t : Term) (k : Nat) where
  node : Term
  depth : Nat
  raw : Needs node k t
  allArgs : ∀ ρ : EnvT, Needs (plug (ups depth ρ) node) k (plug (ups d ρ) t)

def focusM (d : Nat) (t : Term) (path : Path) : Option (FocusM d t path.length) :=
  match path, t with
  | [], t => some ⟨t, d, .here, fun _ => .here⟩
  | false :: p, lam b => do
    let h ← focusM (d + 1) b p
    return ⟨h.node, h.depth, .under h.raw, fun ρ => .under (h.allArgs ρ)⟩
  | bit :: p, app f a => do
    let n ← neutralM d f
    if bit then
      let h ← focusM d a p
      return ⟨h.node, h.depth, .arg n.down.1 h.raw, fun ρ => .arg (n.down.2 ρ) (h.allArgs ρ)⟩
    else
      let h ← focusM d f p
      return ⟨h.node, h.depth, .funPart n.down.1 h.raw,
        fun ρ => .funPart (n.down.2 ρ) (h.allArgs ρ)⟩
  | _, _ => none

def DecreasesM (head : Bool) (m1 : Nat) (P : Term) (m2 : Nat) (Q : Term) : Prop :=
  ∀ (as : List Term), as.length = m1 → ∀ n, Cost head (plug (envOf as) P) n →
    ∃ (bs : List Term), bs.length = m2 ∧ ∃ k, k < n ∧ Cost head (plug (envOf bs) Q) k

theorem DecreasesM.trans (p : DecreasesM h m1 P m2 Q) (q : DecreasesM h m2 Q m3 R) :
    DecreasesM h m1 P m3 R := by
  intro as ha n c
  obtain ⟨bs, hb, j, lt, d⟩ := p as ha n c
  obtain ⟨cs, hc, k, lt', e⟩ := q bs hb j d
  exact ⟨cs, hc, k, Nat.lt_trans lt' lt, e⟩

theorem DecreasesM.endless (cycle : DecreasesM h m P m P) (as : List Term)
    (ha : as.length = m) (n : Nat) : ¬ Cost h (plug (envOf as) P) n := by
  induction n using Nat.strongRecOn generalizing as with
  | ind n ih =>
    intro c
    obtain ⟨bs, hb, k, lt, d⟩ := cycle as ha n c
    exact ih k lt bs hb d

theorem byHeadM (scope : inScope m2 Q = true) (hlen : bs.length = m2)
    (h : Limb.Height.Head P u) (p : Steps u v) (s : Spine (plug (envOf bs) Q) v) :
    DecreasesM true m1 P m2 Q := by
  intro as _ n c
  change Limb.Height.Stops _ _ at c
  obtain ⟨j, lt, a⟩ := c.tail (headPlug h (envOf as))
  obtain ⟨k, le, z⟩ := a.mono (stepsPlug p (envOf as))
  obtain ⟨i, le', t⟩ := (s.plug (envOf as)).project z
  rw [composePlug scope hlen] at t
  exact ⟨bs.map (plug (envOf as)), by simpa using hlen, i,
    Nat.lt_of_le_of_lt (Nat.le_trans le' le) lt, t⟩

theorem bySizeM (scope : inScope m2 Q = true) (hlen : bs.length = m2)
    (p : Steps P v) (pos : k > 0) (sel : FocusM 0 v k) (eq : sel.node = plug (envOf bs) Q) :
    DecreasesM false m1 P m2 Q := by
  rintro as _ n ⟨x, q, nf, rfl⟩
  obtain ⟨_, s, e⟩ := confluence (stepsPlug p (envOf as)) q
  obtain rfl := Limb.Recurrence.same e nf
  have h := sel.allArgs (envOf as)
  rw [eq, composePlug scope hlen] at h
  obtain ⟨y, r, normal, le⟩ := Limb.Recurrence.project h s nf
  exact ⟨bs.map (plug (ups sel.depth (envOf as))), by simpa using hlen, size y, by omega,
    y, r, normal, rfl⟩

structure PhaseM where
  pattern : Term
  paths : List Path
  pos : Path
  args : List Term

def phaseM (head : Bool) (m1 : Nat) (ph : PhaseM) (m2 : Nat) (Q : Term) :
    Option (PLift (DecreasesM head m1 ph.pattern m2 Q)) :=
  if scope : inScope m2 Q = true then
    if hlen : ph.args.length = m2 then
      match head with
      | true => do
        guard (ph.args.all (inScope m1))
        let p :: ps := ph.paths | none
        let ⟨u, h⟩ ← headStep ph.pattern p
        let ⟨v, q⟩ ← walk u ps
        let ⟨t, s⟩ ← spine v ph.pos
        if eq : t = plug (envOf ph.args) Q then
          return ⟨byHeadM scope hlen h q (eq ▸ s)⟩
        else none
      | false => do
        let ⟨v, p⟩ ← walk ph.pattern ph.paths
        let sel ← focusM 0 v ph.pos
        guard (ph.args.all (inScope (sel.depth + m1)))
        if pos : ph.pos.length > 0 then
          if eq : sel.node = plug (envOf ph.args) Q then
            return ⟨bySizeM scope hlen p pos sel eq⟩
          else none
        else none
    else none
  else none

def chainM (head : Bool) (m1 : Nat) (ph : PhaseM) (endM : Nat) (endPat : Term) :
    List PhaseM → Option (PLift (DecreasesM head m1 ph.pattern endM endPat))
  | [] => phaseM head m1 ph endM endPat
  | next :: rest => do
    let p ← phaseM head m1 ph ph.args.length next.pattern
    let q ← chainM head ph.args.length next endM endPat rest
    return ⟨p.down.trans q.down⟩

theorem rejectM (cycle : DecreasesM head m P m P) (hlen : ws.length = m)
    (sel : Needs t k v) (s : Spine b t) (eq : head = false → b = t)
    (inst : b = plug (envOf ws) P) : ¬ HasNormalForm v := by
  rintro ⟨x, p, nf⟩
  obtain ⟨y, q, h, _⟩ := Limb.Recurrence.project sel p nf
  obtain ⟨n, c⟩ := initialCost head ⟨y, q, h⟩ s eq
  exact cycle.endless ws hlen n (inst ▸ c)

def verifiedM (n : Nat) (head : Bool) (pre : List Path) (required left : Path)
    (ws : List Term) (m : PhaseM) (rest : List PhaseM) :
    Option (PLift (∃ t, readLid n = some t ∧ ¬ HasNormalForm t)) := do
  guard (!ws.isEmpty)
  match dec : readLid n with
  | none => none
  | some t =>
    let ⟨v, p⟩ ← walk t pre
    let sel ← focus false 0 v required
    guard (ws.all (inScope sel.depth))
    guard (head || left.isEmpty)
    let ⟨b, s⟩ ← spine sel.node left
    if eq : head = false → b = sel.node then
      if inst : b = plug (envOf ws) m.pattern then
        let cycle ← chainM head ws.length m ws.length m.pattern rest
        return ⟨⟨t, dec, backwards p (rejectM cycle.down rfl sel.raw s eq inst)⟩⟩
      else none
    else none

/-- Prefix notation parser (`vN`, `lT`, `aTU`) for scheme terms. -/
def parseTermAux : Nat → List Char → Option (Term × List Char)
  | 0, _ => none
  | k + 1, 'l' :: cs => do
    let (b, r) ← parseTermAux k cs
    return (lam b, r)
  | k + 1, 'a' :: cs => do
    let (f, tail) ← parseTermAux k cs
    let (a, r) ← parseTermAux k tail
    return (app f a, r)
  | _ + 1, 'v' :: cs => do
    let i ← (String.ofList (cs.takeWhile Char.isDigit)).toNat?
    return (var i, cs.dropWhile Char.isDigit)
  | _ + 1, _ => none

def parseTerm (s : String) : Option Term := do
  let cs := s.toList
  let (t, []) ← parseTermAux (cs.length + 1) cs | none
  return t

def parseTerms (s : String) : Option (List Term) :=
  (s.splitOn ",").mapM parseTerm

def parseSteps (s : String) : Option (List Path) :=
  if s == "-" then some [] else (s.splitOn ",").mapM parsePath

def parsePhase (t paths pos b : String) : Option Phase := do
  return ⟨← parseTerm t, ← parseSteps paths, ← parsePath pos, ← parseTerm b⟩

def parseRest : List String → Option (List Phase)
  | [] => some []
  | t :: paths :: pos :: b :: xs => do return (← parsePhase t paths pos b) :: (← parseRest xs)
  | _ => none

def parsePhaseM (t paths pos bs : String) : Option PhaseM := do
  return ⟨← parseTerm t, ← parseSteps paths, ← parsePath pos, ← parseTerms bs⟩

def parseRestM : List String → Option (List PhaseM)
  | [] => some []
  | t :: paths :: pos :: bs :: xs => do return (← parsePhaseM t paths pos bs) :: (← parseRestM xs)
  | _ => none

def checkLine (line : String) :
    Option {n : Nat // ∃ t, readLid n = some t ∧ ¬ HasNormalForm t} := do
  let kind :: id :: pre :: required :: left :: pat :: arg :: paths :: pos :: b :: xs :=
      line.trimAscii.toString.splitOn " " | none
  guard (kind == "H" || kind == "R")
  let n ← id.toNat?
  if arg.contains ',' then
    let result ← verifiedM n (kind == "H") (← parseSteps pre) (← parsePath required)
      (← parsePath left) (← parseTerms arg) (← parsePhaseM pat paths pos b) (← parseRestM xs)
    return ⟨n, result.down⟩
  else
    let result ← verified n (kind == "H") (← parseSteps pre) (← parsePath required)
      (← parsePath left) (← parseTerm arg) (← parsePhase pat paths pos b) (← parseRest xs)
    return ⟨n, result.down.1⟩

-- Two distinct H phases returning to `F F (w w)`; mutating the return breaks closure.
#guard (checkLine "H 13927852403 - r r aallaav1v1av0v0llaav1v1av0v0v0 lv0 r0 r v0 alaallaav1v1av0v0llaav1v1av0v0av0v0v0 r r av0v0").isSome
#guard (checkLine "H 13927852403 - r r aallaav1v1av0v0llaav1v1av0v0v0 lv0 r0 r v0 alaallaav1v1av0v0llaav1v1av0v0av0v0v0 r r v0").isNone

-- Reentry under two lambdas plus K's extra binder; index 2 instead of 3 captures.
#guard (checkLine "R 86857281 r,r r001 r aaalllav0aaav2v2lv2v2lllav0aaav2v2lv2v2v0lllav0aaav2v2lv2v2 lv2 r00,r0,r,r,r00100000,r0010000,r001000,r001000,r00100,r0010,r0010 r0011 lv3").isSome
#guard (checkLine "R 86857281 r,r r001 r aaalllav0aaav2v2lv2v2lllav0aaav2v2lv2v2v0lllav0aaav2v2lv2v2 lv2 r00,r0,r,r,r00100000,r0010000,r001000,r001000,r00100,r0010,r0010 r0011 lv2").isNone

-- Soundness rejections: non-neutral parameter head, invalid path, empty head steps.
#guard (checkLine "R 11624426264993 - r r av0aallav0aav1v1v0llav0aav1v1v0v0 llv0 r10,r1 r1 v0").isNone
#guard (checkLine "R 21185 - r1 r av0v0 lav0v0 r r1 v0").isNone
#guard (checkLine "H 0 - r r v0 lv0 - r v0").isNone

-- Multi-hole (2-hole) H and R schemes: argument swap and binder-capture rejection.
#guard (checkLine "H 345419854223927 - r r aaalllaaav2v2v0v1lllaaav2v2v0v1v0v1 lv0,llv1 r00,r0,r r v1,v0").isSome
#guard (checkLine "H 345419854223927 - r r aaalllaaav2v2v0v1lllaaav2v2v0v1v0v1 lv0,llv1 r00,r0,r r v0,v0").isNone
#guard (checkLine "R 110343699673458935 - r r aaallllaaav3v3v1v2llllaaav3v3v1v2v0v1 lv0,llv1 r00,r0,r r0 v2,v1").isSome
#guard (checkLine "R 110343699673458935 - r r aaallllaaav3v3v1v2llllaaav3v3v1v2v0v1 lv0,llv1 r00,r0,r r0 v1,v0").isNone

def audit (stream : IO.FS.Stream) (expected : Nat) : IO Unit := do
  let mut seen : Std.HashMap Nat Unit := {}
  let mut count := 0
  repeat
    let line ← stream.getLine
    if line.isEmpty then break
    if line.trimAscii.isEmpty then continue
    count := count + 1
    let some ⟨lid, _⟩ := checkLine line
      | throw (IO.userError s!"Scheme rejected at line {count}")
    if seen.contains lid then
      throw (IO.userError s!"Duplicate scheme LID {lid} at line {count}")
    unless count ≤ expected do
      throw (IO.userError s!"Scheme count exceeded {expected} at line {count}")
    seen := seen.insert lid ()
  unless count == expected do
    throw (IO.userError s!"Expected {expected} schemes, read {count}")
  IO.println s!"Verified {count} divergence schemes"

end Limb.Theory.Schemes
