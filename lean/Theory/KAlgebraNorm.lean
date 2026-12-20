import Trap
import Verify
import Theory.EndoClassesCore

/-!
`KAlgebraNorm.lean` — Generalized pure-β `K`-algebra DAG normalizer verifier (tag `BKAlg`).
Verifies `BKAlg <bits> <payload>` for `(mode, g, p, q, r)`:
`G := λa. a^g (H a)`, `H a := λb. a^p (b (Psi b))`, `Psi b := λc. K^q (b (K^r c))`,
`root := (λa. a a) G` (`mode = 0`) or `G G` (`mode = 1`).
Uses `O(log N)` `BinMap`, purity `E1 = ClsArr ClsS ClsS` (`EndoClassesCore`), affine `K`-rules `(d, m)`.
Zero Mathlib, zero `sorry`/`axiom`/`partial`/`unsafe`/`native_decide`, standard axioms only.
-/
namespace Limb.Theory.KAlgebraNorm
open Limb.Trap Limb.Trap.Term Limb.Verify Limb.Theory.Church Limb.Theory.SimpleTypes
open Limb.Theory.DecoratedChurch Limb.Theory.EndoClasses

def ClosedTerm (t : Term) : Prop := ∀ d, lift d t = t
theorem closed_subst {t u : Term} (ht : ClosedTerm t) (d : Nat) : subst d u t = t := by
  have h1 := sub_lift t u d; rwa [ht d] at h1
theorem closed_lift_zero {t : Term} (ht : ClosedTerm t) : lift 0 t = t := ht 0

theorem lift_lift_comm (c : Term) : ∀ k d, k ≤ d → lift (d + 1) (lift k c) = lift k (lift d c) := by
  induction c with
  | var i => intro k d hkd; simp only [lift]; by_cases hk : i < k <;> by_cases hd : i < d <;> simp [hk, hd] <;> omega
  | lam b ih => intro k d hkd; exact congrArg lam (ih (k + 1) (d + 1) (by omega))
  | app f a ihf iha => intro k d hkd; simp only [lift, ihf k d hkd, iha k d hkd]
def liftN : Nat → Term → Term | 0, t => t | k + 1, t => lift 0 (liftN k t)
theorem liftN_closed {t : Term} (ht : ClosedTerm t) : ∀ k, liftN k t = t | 0 => rfl | k + 1 => by simp [liftN, liftN_closed ht k, ht 0]
theorem liftN_lift0 (u : Term) : ∀ n, liftN n (lift 0 u) = liftN (n + 1) u | 0 => rfl | n + 1 => by simp only [liftN]; rw [liftN_lift0 u n]; rfl
theorem liftN_add_eq (a b : Nat) (c : Term) : liftN a (liftN b c) = liftN (a + b) c := by
  induction a with | zero => simp [liftN] | succ a ih => simp [liftN, ih, Nat.succ_add]
theorem liftN_app (q : Nat) (f a : Term) : liftN q (app f a) = app (liftN q f) (liftN q a) := by
  induction q with | zero => rfl | succ _ ih => simp only [liftN, ih, lift]
theorem lift_liftN_le (c : Term) : ∀ m d, d ≤ m → lift d (liftN m c) = liftN (m + 1) c
  | 0, d, hd => by cases d with | zero => rfl | succ _ => omega
  | m + 1, 0, _ => rfl
  | m + 1, d + 1, hd => by rw [liftN, lift_lift_comm _ 0 d (Nat.zero_le d), lift_liftN_le c m d (by omega)]; rfl
theorem hasNF_liftN_iff : ∀ k (t : Term), HasNormalForm (liftN k t) ↔ HasNormalForm t
  | 0, _ => Iff.rfl | k + 1, t => (hasNF_lift_iff 0 (liftN k t)).trans (hasNF_liftN_iff k t)
theorem subst_liftN_succ (a c : Term) : ∀ k, subst k a (liftN (k + 1) c) = liftN k c
  | 0 => sub_lift c a 0 | k + 1 => by rw [← lift_liftN_le c (k + 1) (k + 1) (Nat.le_refl _), sub_lift]
def mkK : Nat → Term → Term | 0, x => x | n + 1, x => lam (mkK n x)
def appPow : Nat → Term → Term → Term | 0, _, y => y | p + 1, a, y => app a (appPow p a y)
theorem appPow_congr (k : Nat) (a : Term) {u v : Term} (h : BetaConv u v) : BetaConv (appPow k a u) (appPow k a v) := by
  induction k with | zero => exact h | succ _ ih => exact (BetaConv.refl _).app_congr ih
theorem lift_mkK (d : Nat) (x : Term) : ∀ n, lift d (mkK n x) = mkK n (lift (d + n) x)
  | 0 => by simp [mkK] | n + 1 => by simp only [mkK, lift, lift_mkK (d + 1) x n, show d + 1 + n = d + (n + 1) by omega]
theorem subst_mkK (d : Nat) (u x : Term) : ∀ n, subst d u (mkK n x) = mkK n (subst (d + n) (liftN n u) x)
  | 0 => by simp [mkK, liftN] | n + 1 => by simp only [mkK, subst]; rw [subst_mkK (d + 1) (lift 0 u) x n, liftN_lift0]; simp only [show d + 1 + n = d + (n + 1) by omega]
theorem lift_appPow (d : Nat) (a y : Term) : ∀ p, lift d (appPow p a y) = appPow p (lift d a) (lift d y)
  | 0 => rfl | p + 1 => by simp [appPow, lift, lift_appPow d a y p]
theorem subst_appPow (d : Nat) (u a y : Term) : ∀ p, subst d u (appPow p a y) = appPow p (subst d u a) (subst d u y)
  | 0 => rfl | p + 1 => by simp [appPow, subst, subst_appPow d u a y p]
theorem closed_mkK {x : Term} (hx : ClosedTerm x) : ∀ n, ClosedTerm (mkK n x)
  | 0 => hx | n + 1 => fun d => by simp [mkK, lift, closed_mkK hx n (d + 1)]
theorem mkK_add (m n : Nat) (x : Term) : mkK m (mkK n x) = mkK (m + n) x := by
  induction m with | zero => simp [mkK] | succ m ih => simp [mkK, ih, Nat.succ_add]
theorem mkK_betaConv (n : Nat) {t u : Term} (h : BetaConv t u) : BetaConv (mkK n t) (mkK n u) := by
  induction n with | zero => exact h | succ _ ih => exact ih.lam_congr
theorem hasNF_mkK {x : Term} (hx : HasNormalForm x) : ∀ n, HasNormalForm (mkK n x)
  | 0 => hx | n + 1 => by obtain ⟨nf, st, hnf⟩ := hasNF_mkK hx n; exact ⟨lam nf, st.context lam Beta.body, fun ⟨_, hb⟩ => by cases hb with | body hb' => exact hnf ⟨_, hb'⟩⟩
theorem hasNF_lam_of_subst0 {b : Term} (h : HasNormalForm (subst 0 (var 0) b)) : HasNormalForm (lam b) := by
  obtain ⟨nf, st, hnf⟩ := (hasNF_subst_var_iff 0 0 b).mp h
  exact ⟨lam nf, st.context lam Beta.body, fun ⟨_, hb⟩ => by cases hb with | body hb' => exact hnf ⟨_, hb'⟩⟩
theorem mkK_app_step (n : Nat) {x y : Term} (hx : ClosedTerm x) : BetaConv (app (mkK (n + 1) x) y) (mkK n x) :=
  .of_steps (.next .root (by rw [closed_subst (closed_mkK hx n) 0]; exact .refl))

def mkPsiSelf (q r : Nat) : Term := lam (mkK q (app (var (1 + q)) (mkK r (var (q + r)))))
def mkPsi (q r : Nat) (b : Term) : Term := lam (mkK q (app b (mkK r (var (q + r)))))
def mkH (p q r : Nat) (a : Term) : Term := lam (appPow p a (app (var 0) (mkPsiSelf q r)))
def mkG (g p q r : Nat) : Term := lam (appPow g (var 0) (lam (appPow p (var 1) (app (var 0) (mkPsiSelf q r)))))
def mkRoot (mode g p q r : Nat) : Term :=
  if mode == 0 then app (lam (app (var 0) (var 0))) (mkG g p q r) else app (mkG g p q r) (mkG g p q r)

theorem lift_mkPsiSelf (q r : Nat) {d : Nat} (hd : 1 ≤ d) : lift d (mkPsiSelf q r) = mkPsiSelf q r := by
  simp only [mkPsiSelf, lift, lift_mkK, show 1 + q < d + 1 + q by omega, show q + r < d + 1 + q + r by omega, ↓reduceIte]
theorem subst_mkPsiSelf (q r : Nat) (u : Term) : subst 0 u (mkPsiSelf q r) = mkPsi q r (liftN (1 + q) u) := by
  simp [mkPsiSelf, mkPsi, subst, subst_mkK, show q + r < 1 + q + r by omega, liftN_lift0, show q + 1 = 1 + q by omega]
theorem closed_mkPsi {q r : Nat} {b : Term} (hb : ClosedTerm b) : ClosedTerm (mkPsi q r b) := fun d => by simp only [mkPsi, lift, lift_mkK, hb (d + 1 + q), show q + r < d + 1 + q + r by omega, ↓reduceIte]
theorem closed_mkH {p q r : Nat} {a : Term} (ha : ClosedTerm a) : ClosedTerm (mkH p q r a) := fun d => by simp only [mkH, lift, lift_appPow, ha (d + 1), show 0 < d + 1 by omega, ↓reduceIte, lift_mkPsiSelf q r (d := d + 1) (by omega)]
theorem closed_mkG (g p q r : Nat) : ClosedTerm (mkG g p q r) := fun d => by simp only [mkG, lift, lift_appPow, show 0 < d + 1 by omega, show 1 < d + 2 by omega, show 0 < d + 2 by omega, ↓reduceIte, lift_mkPsiSelf q r (d := d + 2) (by omega)]

theorem termG_app_step (g p q r : Nat) {x : Term} (hx : ClosedTerm x) :
    BetaConv (app (mkG g p q r) x) (appPow g x (mkH p q r x)) := by
  refine .of_steps (.next .root ?_)
  have hs : subst 1 (lift 0 x) (mkPsiSelf q r) = mkPsiSelf q r := by
    have h := sub_lift (mkPsiSelf q r) (lift 0 x) 1; rwa [lift_mkPsiSelf q r (Nat.le_refl 1)] at h
  simp only [mkH, subst, subst_appPow, Nat.zero_add]; rw [hs]; simp [closed_lift_zero hx]; exact .refl
theorem mkH_app_step (p q r : Nat) {a x : Term} (ha : ClosedTerm a) (hx : ClosedTerm x) :
    BetaConv (app (mkH p q r a) x) (appPow p a (app x (mkPsi q r x))) := by
  refine .of_steps (.next .root ?_)
  simp [subst, subst_appPow, closed_subst ha 0, subst_mkPsiSelf, liftN_closed hx]; exact .refl
theorem mkH_app_k_step (p q r : Nat) {a x : Term} {n : Nat} (ha : ClosedTerm a) (hx : ClosedTerm x) :
    BetaConv (app (mkH p q r a) (mkK (n + 1) x)) (appPow p a (mkK n x)) := by
  refine (mkH_app_step p q r ha (closed_mkK hx (n + 1))).trans ?_
  have hs := mkK_app_step n (y := mkPsi q r (mkK (n + 1) x)) hx
  induction p with | zero => exact hs | succ _ ih => exact (BetaConv.refl _).app_congr ih
theorem mkPsi_app_step (q r : Nat) {b x : Term} (hb : ClosedTerm b) (hx : ClosedTerm x) :
    BetaConv (app (mkPsi q r b) x) (mkK q (app b (mkK r x))) := by
  refine .of_steps (.next .root ?_)
  simp [subst, subst_mkK, Nat.zero_add, closed_subst hb q, liftN_closed hx]; exact .refl

def E1 : Cls := ClsArr ClsS ClsS
theorem lam_lift0_in_ClsS {x : Term} (hs : ClsS x) : ClsS (lam (lift 0 x)) := by
  have hnf : HasNormalForm (lam (lift 0 x)) := by
    obtain ⟨nf, st, hn⟩ := (hasNF_lift_iff 0 x).mpr hs.1
    exact ⟨lam nf, st.context lam Beta.body, fun ⟨_, hb⟩ => by cases hb with | body hb' => exact hn ⟨_, hb'⟩⟩
  refine ⟨hnf, fun xs hxs => by cases xs with
    | nil => exact hnf
    | cons a rest => exact (BetaConv.of_steps (steps_appList (.next (by have := Beta.root (b := lift 0 x) (a := a); rwa [sub_lift] at this) .refl) rest)).hasNormalForm_iff.mpr (hs.2 rest (fun y hy => hxs y (List.mem_cons_of_mem _ hy)))⟩
theorem mkK_liftN_in_ClsS : ∀ q {t : Term}, ClsS t → ClsS (mkK q (liftN q t))
  | 0, _, ht => ht
  | q + 1, t, ht => by have h := lam_lift0_in_ClsS (mkK_liftN_in_ClsS q ht); rw [lift_mkK, Nat.zero_add, lift_liftN_le t q q (Nat.le_refl _)] at h; simpa [mkK] using h
theorem liftN_mkK_liftN (q r : Nat) (c : Term) : liftN q (mkK r (liftN r c)) = mkK r (liftN (q + r) c) := by
  induction q with | zero => simp [liftN] | succ q ih =>
    simp only [liftN, ih, lift_mkK, Nat.zero_add, show Nat.succ q + r = q + r + 1 by omega]
    exact congrArg (mkK r) (lift_liftN_le c (q + r) r (by omega))
theorem appPow_E1_in_ClsS {a y : Term} (ha : E1 a) (hy : ClsS y) : ∀ p, ClsS (appPow p a y)
  | 0 => hy | p + 1 => ha.2 _ (appPow_E1_in_ClsS ha hy p)

theorem mkPsi_S_any_in_ClsS (q r : Nat) {x : Term} (hs : ClsS x) : ClsS (mkPsi q r (liftN (1 + q) x)) := by
  have hApp : ∀ c, HasNormalForm c → ClsS (app (mkPsi q r (liftN (1 + q) x)) c) := by
    intro c hc
    have hstep : BetaConv (app (mkPsi q r (liftN (1 + q) x)) c) (mkK q (liftN q (app x (mkK r (liftN r c))))) := by
      refine .of_steps (.next .root ?_)
      simp [subst, subst_mkK, Nat.zero_add, show 1 + q = q + 1 by omega, subst_liftN_succ,
        liftN_add_eq, show r + q = q + r by omega, liftN_app, liftN_mkK_liftN]; exact .refl
    exact closed_ClsS _ _ hstep.symm
      (mkK_liftN_in_ClsS q (cls_S_app cls_norm_Any x _ hs (hasNF_mkK ((hasNF_liftN_iff r c).mpr hc) r)))
  have hnf0 := hasNF_lam_of_subst0 ((BetaConv.of_steps (.next .root .refl)).hasNormalForm_iff.mp (hApp (var 0) (var_in_ClsS 0).1).1)
  exact ⟨hnf0, fun xs hxs => by cases xs with
    | nil => exact hnf0
    | cons a rest => exact (hApp a (hxs a (List.mem_cons_self ..))).2 rest (fun y hy => hxs y (List.mem_cons_of_mem _ hy))⟩

theorem mkH_in_E1 (p q r : Nat) {a : Term} (haC : ClosedTerm a) (ha : E1 a) : E1 (mkH p q r a) := by
  have hApp : ∀ x, ClsS x → ClsS (app (mkH p q r a) x) := fun x hx =>
    closed_ClsS _ _ (BetaConv.of_steps (.next .root (by
      simp [subst, subst_appPow, closed_subst haC 0, subst_mkPsiSelf]; exact .refl))).symm
      (appPow_E1_in_ClsS ha (cls_S_app cls_norm_S x _ hx (mkPsi_S_any_in_ClsS q r hx)) p)
  exact ⟨hasNF_lam_of_subst0 ((BetaConv.of_steps (.next .root .refl)).hasNormalForm_iff.mp (hApp (var 0) (var_in_ClsS 0)).1), hApp⟩

theorem mkPsi_in_E1 (q r : Nat) {b : Term} (hbC : ClosedTerm b) (hb : E1 b) : E1 (mkPsi q r b) := by
  have hApp : ∀ c, ClsS c → ClsS (app (mkPsi q r b) c) := fun c hc =>
    closed_ClsS _ _ (BetaConv.of_steps (.next .root (by
      simp [subst, subst_mkK, Nat.zero_add, closed_subst hbC q,
        liftN_add_eq, show r + q = q + r by omega, liftN_app, liftN_closed hbC q, liftN_mkK_liftN]; exact .refl))).symm
      (mkK_liftN_in_ClsS q (hb.2 _ (mkK_liftN_in_ClsS r hc)))
  exact ⟨hasNF_lam_of_subst0 ((BetaConv.of_steps (.next .root .refl)).hasNormalForm_iff.mp (hApp (var 0) (var_in_ClsS 0)).1), hApp⟩

theorem mkG_in_E1 (g p q r : Nat) (hg : 0 < g) : E1 (mkG g p q r) := by
  have hvN : ∀ k, liftN k (var 0) = var k := fun k => by induction k with | zero => rfl | succ _ ih => simp [liftN, ih, lift]
  have hpow : ∀ k a y, appPow (k + 1) a y = appPow k a (app a y) := fun k a y => by
    induction k with | zero => rfl | succ _ ih => exact congrArg (app a) ih
  have hApp : ∀ x, ClsS x → ClsS (app (mkG g p q r) x) := by
    intro x hx
    have hstep : BetaConv (app (mkG g p q r) x) (appPow g x (lam (appPow p (lift 0 x) (app (var 0) (mkPsiSelf q r))))) := by
      refine .of_steps (.next .root ?_)
      have hs : subst 1 (lift 0 x) (mkPsiSelf q r) = mkPsiSelf q r := by
        have h := sub_lift (mkPsiSelf q r) (lift 0 x) 1; rwa [lift_mkPsiSelf q r (Nat.le_refl 1)] at h
      simp [subst, subst_appPow, hs]; exact .refl
    have hpsi0 : ClsS (mkPsiSelf q r) := by
      have h := mkPsi_S_any_in_ClsS q r (var_in_ClsS 0); rw [hvN (1 + q)] at h; exact h
    have hbody : ClsS (appPow p x (app (var 0) (mkPsiSelf q r))) := by
      have h0 := cls_S_app cls_norm_S (var 0) _ (var_in_ClsS 0) hpsi0
      clear hpsi0 hstep hg; induction p with | zero => exact h0 | succ _ ih => exact cls_S_app cls_norm_S x _ hx ih
    have hsub : subst 0 (var 0) (appPow p (lift 0 x) (app (var 0) (mkPsiSelf q r))) =
        appPow p x (app (var 0) (mkPsiSelf q r)) := by
      simp [subst, subst_appPow, sub_lift, subst_mkPsiSelf, hvN (1 + q)]; rfl
    have hlam_nf := hasNF_lam_of_subst0 (hsub ▸ hbody.1)
    cases g with
    | zero => omega
    | succ g' =>
      refine closed_ClsS _ _ hstep.symm ?_; rw [hpow]
      have h0 := cls_S_app cls_norm_Any x _ hx hlam_nf
      clear hstep hlam_nf hsub hbody hpsi0 hg hpow
      induction g' with | zero => exact h0 | succ _ ih => exact cls_S_app cls_norm_S x _ hx ih
  exact ⟨hasNF_lam_of_subst0 ((BetaConv.of_steps (.next .root .refl)).hasNormalForm_iff.mp (hApp (var 0) (var_in_ClsS 0)).1), hApp⟩

inductive BinMap (α : Type) where | leaf (v : α) | node (l r : BinMap α)
def BinMap.get : BinMap α → Nat → α
  | .leaf v, _ => v | .node l r, i => if i % 2 == 0 then l.get (i / 2) else r.get (i / 2)
def BinMap.set (d : α) : BinMap α → Nat → α → Nat → BinMap α
  | _, _, v, 0 => .leaf v
  | .leaf e, i, v, f + 1 => if i % 2 == 0 then .node (set d (.leaf e) (i / 2) v f) (.leaf e) else .node (.leaf e) (set d (.leaf e) (i / 2) v f)
  | .node l r, i, v, f + 1 => if i % 2 == 0 then .node (set d l (i / 2) v f) r else .node l (set d r (i / 2) v f)

def allChunk (f : Nat → Bool) (lo : Nat) : Nat → Bool | 0 => true | n + 1 => f lo && allChunk f (lo + 1) n
theorem allChunk_sound (f : Nat → Bool) : ∀ n lo, allChunk f lo n = true → ∀ i, lo ≤ i → i < lo + n → f i = true
  | 0, _, _, _, hlo, hhi => by omega
  | n + 1, lo, h, i, hlo, hhi => by
    simp only [allChunk, Bool.and_eq_true] at h
    by_cases heq : i = lo; subst heq; exact h.1; exact allChunk_sound f n (lo + 1) h.2 i (by omega) (by omega)
def allBlocks (f : Nat → Bool) (blk lo : Nat) : Nat → Bool | 0 => true | b + 1 => allChunk f lo blk && allBlocks f blk (lo + blk) b
theorem allBlocks_sound (f : Nat → Bool) (blk : Nat) : ∀ b lo, allBlocks f blk lo b = true → ∀ i, lo ≤ i → i < lo + b * blk → f i = true
  | 0, _, _, _, hlo, hhi => by simp at hhi; omega
  | b + 1, lo, h, i, hlo, hhi => by
    simp only [allBlocks, Bool.and_eq_true] at h
    by_cases hlt : i < lo + blk; exact allChunk_sound f blk lo h.1 i hlo hlt
    exact allBlocks_sound f blk b (lo + blk) h.2 i (by omega) (by rw [Nat.succ_mul] at hhi; omega)
def allUpto (f : Nat → Bool) (n : Nat) : Bool := allBlocks f 32 0 (n / 32) && allChunk f ((n / 32) * 32) (n % 32)
theorem allUpto_sound (f : Nat → Bool) (n : Nat) (h : allUpto f n = true) : ∀ i, i < n → f i = true := by
  intro i hi; simp only [allUpto, Bool.and_eq_true] at h
  by_cases hlt : i < (n / 32) * 32; exact allBlocks_sound f 32 (n / 32) 0 h.1 i (Nat.zero_le i) (by omega)
  exact allChunk_sound f (n % 32) ((n / 32) * 32) h.2 i (by omega) (by omega)

inductive SymNode where | G | H (a : Nat) | Psi (b : Nat) | K (n x : Nat) deriving DecidableEq, Repr, Inhabited
inductive StepRule where
  | kRule | gApp (is : List Nat) | hAppK (is : List Nat) | hApp (i0 : Nat) (is : List Nat)
  | psiApp (i0 : Nat) | kApp | psiKApp deriving DecidableEq, Repr, Inhabited
structure CertStep where
  f : Nat
  x : Nat
  r : Nat
  rule : StepRule
  deriving DecidableEq, Repr, Inhabited

def denoteAt (g p q r : Nat) (nodes : Nat → SymNode) : Nat → Term
  | 0 => mkG g p q r
  | i + 1 => match nodes (i + 1) with
    | .G => mkG g p q r
    | .H a => if a < i + 1 then mkH p q r (denoteAt g p q r nodes a) else mkG g p q r
    | .Psi b => if b < i + 1 then mkPsi q r (denoteAt g p q r nodes b) else mkG g p q r
    | .K n x => if x < i + 1 then mkK n (denoteAt g p q r nodes x) else mkG g p q r

theorem closed_denoteAt (g p q r : Nat) (nodes : Nat → SymNode) : ∀ i, ClosedTerm (denoteAt g p q r nodes i) := by
  intro i; induction i using Nat.strongRecOn with | ind i ih =>
    cases i with | zero => rw [denoteAt]; exact closed_mkG g p q r | succ i =>
      simp only [denoteAt]; cases nodes (i + 1) with
      | G => exact closed_mkG g p q r
      | H a => by_cases ha : a < i + 1; simp only [ha, ↓reduceIte]; exact closed_mkH (ih a ha); simp only [ha, ↓reduceIte]; exact closed_mkG g p q r
      | Psi b => by_cases hb : b < i + 1; simp only [hb, ↓reduceIte]; exact closed_mkPsi (ih b hb); simp only [hb, ↓reduceIte]; exact closed_mkG g p q r
      | K n x => by_cases hx : x < i + 1; simp only [hx, ↓reduceIte]; exact closed_mkK (ih x hx) n; simp only [hx, ↓reduceIte]; exact closed_mkG g p q r

def expH (p : Nat) : Option (Int × Nat) → Option (Int × Nat)
  | none => none
  | some (da, ma) => if p == 0 then some (1, 1) else some ((p : Int) * da + 1, Int.toNat (max ((ma : Int) + 1) ((ma : Int) + 1 + ((p : Int) - 1) * da)))
def expPsi (q r : Nat) : Option (Int × Nat) → Option (Int × Nat)
  | none => none | some (db, mb) => some (db - (q : Int) - (r : Int), mb - r)
def checkNodeMeta (p q r : Nat) (nodes : Nat → SymNode) (pures : Nat → Bool) (krules : Nat → Option (Int × Nat)) : Nat → Bool
  | 0 => decide (pures 0 = true ∧ krules 0 = some (1, 1))
  | k + 1 => match nodes (k + 1) with
    | .G => decide (pures (k + 1) = true ∧ krules (k + 1) = some (1, 1))
    | .H a => if a < k + 1 then decide (pures (k + 1) = pures a ∧ krules (k + 1) = expH p (krules a)) else false
    | .Psi b => if b < k + 1 then decide (pures (k + 1) = pures b ∧ krules (k + 1) = expPsi q r (krules b)) else false
    | .K _ x => decide (x < k + 1 ∧ pures (k + 1) = false ∧ krules (k + 1) = none)

theorem pures_sound (g p q r : Nat) (hg : 0 < g) (nodes : Nat → SymNode) (pures : Nat → Bool)
    (krules : Nat → Option (Int × Nat)) (nNodes : Nat)
    (hall : ∀ i < nNodes, checkNodeMeta p q r nodes pures krules i = true) :
    ∀ i < nNodes, pures i = true → E1 (denoteAt g p q r nodes i) := by
  intro i; induction i using Nat.strongRecOn with
  | ind i ih =>
    intro hi hp; have hc := hall i hi
    cases i with
    | zero => rw [denoteAt]; exact mkG_in_E1 g p q r hg
    | succ k =>
      simp only [checkNodeMeta] at hc; simp only [denoteAt]; cases hnd : nodes (k + 1) with
      | G => exact mkG_in_E1 g p q r hg
      | H a =>
        simp only [hnd] at hc; split at hc
        · rename_i ha; simp only [decide_eq_true_eq] at hc; simp only [ha, ↓reduceIte]
          exact mkH_in_E1 p q r (closed_denoteAt g p q r nodes a) (ih a ha (Nat.lt_trans ha hi) (hc.1 ▸ hp))
        · contradiction
      | Psi b =>
        simp only [hnd] at hc; split at hc
        · rename_i hb; simp only [decide_eq_true_eq] at hc; simp only [hb, ↓reduceIte]
          exact mkPsi_in_E1 q r (closed_denoteAt g p q r nodes b) (ih b hb (Nat.lt_trans hb hi) (hc.1 ▸ hp))
        · contradiction
      | K _ _ => simp only [hnd, decide_eq_true_eq] at hc; rw [hc.2.1] at hp; contradiction

theorem appPow_krule_sound {a x : Term} {da : Int} {ma : Nat}
    (hstep : ∀ m, ma ≤ m → ∃ res : Nat, (res : Int) = (m : Int) - da ∧ BetaConv (app a (mkK m x)) (mkK res x)) (p : Nat) :
    ∀ m : Nat, (ma : Int) ≤ (m : Int) → (ma : Int) + ((p : Int) - 1) * da ≤ (m : Int) →
      ∃ res : Nat, (res : Int) = (m : Int) - (p : Int) * da ∧ BetaConv (appPow p a (mkK m x)) (mkK res x) := by
  induction p with
  | zero => intro m _ _; exact ⟨m, by omega, .refl _⟩
  | succ p ih =>
    intro m h1 h2; cases p with
    | zero => obtain ⟨r1, hr1, hc1⟩ := hstep m (by omega); exact ⟨r1, by omega, hc1⟩
    | succ p' =>
      have hprev : (ma : Int) + (((p' + 1 : Nat) : Int) - 1) * da ≤ (m : Int) := by
        by_cases hda : 0 ≤ da
        · have heq : ((p' + 2 : Nat) : Int) - 1 = (p' : Int) + 1 := by omega
          have h1' : (p' : Int) * da ≤ ((p' : Int) + 1) * da := by rw [Int.add_mul, Int.one_mul]; omega
          rw [heq] at h2; rw [show ((p' + 1 : Nat) : Int) - 1 = (p' : Int) by omega]; omega
        · have hle := Int.mul_nonpos_of_nonneg_of_nonpos (a := (p' : Int)) (b := da) (by omega) (by omega)
          rw [show ((p' + 1 : Nat) : Int) - 1 = (p' : Int) by omega]; omega
      obtain ⟨r1, hr1, hc1⟩ := ih m h1 hprev
      obtain ⟨r2, hr2, hc2⟩ := hstep r1 (by rw [show ((p' + 2 : Nat) : Int) - 1 = ((p' + 1 : Nat) : Int) by omega] at h2; omega)
      refine ⟨r2, ?_, ((BetaConv.refl _).app_congr hc1).trans hc2⟩
      have hmul : ((p' + 2 : Nat) : Int) * da = ((p' + 1 : Nat) : Int) * da + da := by
        rw [show ((p' + 2 : Nat) : Int) = ((p' + 1 : Nat) : Int) + 1 by omega, Int.add_mul, Int.one_mul]
      rw [hmul]; omega

theorem krules_sound (g p q r : Nat) (hg : 0 < g) (nodes : Nat → SymNode) (pures : Nat → Bool)
    (krules : Nat → Option (Int × Nat)) (nNodes : Nat)
    (hall : ∀ i < nNodes, checkNodeMeta p q r nodes pures krules i = true) :
    ∀ i < nNodes, ∀ d mm, krules i = some (d, mm) → ∀ (m : Nat) (x : Term), ClosedTerm x → mm ≤ m →
      ∃ res : Nat, (res : Int) = (m : Int) - d ∧ BetaConv (app (denoteAt g p q r nodes i) (mkK m x)) (mkK res x) := by
  intro i; induction i using Nat.strongRecOn with
  | ind i ih =>
    intro hi d mm hk m x hx hm; have hc := hall i hi
    have hG : ∀ mv : Nat, 1 ≤ mv → ∃ res : Nat, (res : Int) = (mv : Int) - 1 ∧ BetaConv (app (mkG g p q r) (mkK mv x)) (mkK res x) := by
      intro mv h1; cases mv with
      | zero => omega
      | succ m' =>
        refine ⟨m', by omega, (termG_app_step g p q r (closed_mkK hx (m' + 1))).trans ?_⟩
        cases g with
        | zero => omega
        | succ g' => exact mkK_app_step m' (y := appPow g' (mkK (m' + 1) x) (mkH p q r (mkK (m' + 1) x))) hx
    cases i with
    | zero => simp only [checkNodeMeta, decide_eq_true_eq] at hc; rw [hc.2, Option.some.injEq, Prod.mk.injEq] at hk; obtain ⟨rfl, rfl⟩ := hk; rw [denoteAt]; exact hG m hm
    | succ k =>
      simp only [checkNodeMeta] at hc; simp only [denoteAt]; cases hnd : nodes (k + 1) with
      | G => simp only [hnd, decide_eq_true_eq] at hc; rw [hc.2, Option.some.injEq, Prod.mk.injEq] at hk; obtain ⟨rfl, rfl⟩ := hk; exact hG m hm
      | H a =>
        simp only [hnd] at hc; split at hc
        · rename_i ha; simp only [decide_eq_true_eq] at hc; simp only [ha, ↓reduceIte]
          have hkr := hc.2; rw [hk] at hkr; cases hka : krules a with
          | none => simp [expH, hka] at hkr
          | some pa =>
            obtain ⟨da, ma⟩ := pa; simp only [expH, hka] at hkr
            by_cases hp0 : p = 0
            · subst hp0; simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hkr; obtain ⟨rfl, rfl⟩ := hkr
              cases m with | zero => omega | succ m' => exact ⟨m', by omega, by simpa [appPow] using mkH_app_k_step 0 q r (closed_denoteAt g 0 q r nodes a) hx⟩
            · have hpb : (p == 0) = false := by simpa using hp0
              simp only [hpb, Bool.false_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hkr; obtain ⟨rfl, rfl⟩ := hkr
              cases m with | zero => omega | succ m' =>
                obtain ⟨res, hres, hbc⟩ := appPow_krule_sound (fun mv hmv => ih a ha (Nat.lt_trans ha hi) da ma hka mv x hx hmv) p m' (by omega) (by omega)
                exact ⟨res, by omega, (mkH_app_k_step p q r (closed_denoteAt g p q r nodes a) hx).trans hbc⟩
        · contradiction
      | Psi b =>
        simp only [hnd] at hc; split at hc
        · rename_i hb; simp only [decide_eq_true_eq] at hc; simp only [hb, ↓reduceIte]
          have hkr := hc.2; rw [hk] at hkr; cases hkb : krules b with
          | none => simp [expPsi, hkb] at hkr
          | some pb =>
            obtain ⟨db, mb⟩ := pb; simp only [expPsi, hkb, Option.some.injEq, Prod.mk.injEq] at hkr; obtain ⟨rfl, rfl⟩ := hkr
            obtain ⟨rb, hrb, hcb⟩ := ih b hb (Nat.lt_trans hb hi) db mb hkb (m + r) x hx (by omega)
            refine ⟨q + rb, by omega, ?_⟩
            have s1 := mkPsi_app_step q r (closed_denoteAt g p q r nodes b) (closed_mkK hx m)
            rw [show mkK r (mkK m x) = mkK (m + r) x by rw [mkK_add]; congr 1; omega] at s1
            have s2 := mkK_betaConv q hcb; rw [mkK_add] at s2; exact s1.trans s2
        · contradiction
      | K _ _ => simp only [hnd, decide_eq_true_eq] at hc; rw [hc.2.2] at hk; contradiction

def hasNFNode (nodes : Nat → SymNode) (pures : Nat → Bool) (nNodes i : Nat) : Bool :=
  if i < nNodes then if pures i then true else match i with
    | 0 => true | k + 1 => match nodes (k + 1) with | .K _ x => decide (x < k + 1) && pures x | _ => false
  else false
theorem hasNFNode_sound (g p q r : Nat) (hg : 0 < g) (nodes : Nat → SymNode) (pures : Nat → Bool)
    (krules : Nat → Option (Int × Nat)) (nNodes : Nat)
    (hall : ∀ i < nNodes, checkNodeMeta p q r nodes pures krules i = true)
    {i : Nat} (h : hasNFNode nodes pures nNodes i = true) : HasNormalForm (denoteAt g p q r nodes i) := by
  unfold hasNFNode at h; split at h
  · rename_i hi; cases hp : pures i with
    | true => exact (pures_sound g p q r hg nodes pures krules nNodes hall i hi hp).1
    | false =>
      simp only [hp, Bool.false_eq_true, ↓reduceIte] at h
      cases i with | zero => rw [denoteAt]; exact (mkG_in_E1 g p q r hg).1 | succ k =>
        simp only [denoteAt]; cases hnd : nodes (k + 1) with
        | K n x =>
          simp only [hnd, Bool.and_eq_true, decide_eq_true_eq] at h; simp only [h.1, ↓reduceIte]
          exact hasNF_mkK (pures_sound g p q r hg nodes pures krules nNodes hall x (Nat.lt_trans h.1 hi) h.2).1 n
        | _ => simp [hnd] at h
  · contradiction

def kDecomp (nodes : Nat → SymNode) : Nat → Nat × Nat
  | 0 => (0, 0) | i + 1 => match nodes (i + 1) with | .K n x => if x < i + 1 then (n, x) else (0, i + 1) | _ => (0, i + 1)
theorem kDecomp_sound (g p q r : Nat) (nodes : Nat → SymNode) (i : Nat) :
    denoteAt g p q r nodes i = mkK (kDecomp nodes i).1 (denoteAt g p q r nodes (kDecomp nodes i).2) := by
  cases i with | zero => simp [kDecomp, mkK] | succ k =>
    simp only [kDecomp]; cases hnd : nodes (k + 1) with
    | K n x => by_cases hx : x < k + 1 <;> simp [hx, denoteAt, hnd, mkK] | _ => simp [mkK]
def eqAsK (nodes : Nat → SymNode) (target n base : Nat) : Bool :=
  let (nt, bt) := kDecomp nodes target; let (nb, bb) := kDecomp nodes base; decide (bt = bb ∧ nt = n + nb)
theorem eqAsK_sound (g p q r : Nat) (nodes : Nat → SymNode) {target n base : Nat} (h : eqAsK nodes target n base = true) :
    denoteAt g p q r nodes target = mkK n (denoteAt g p q r nodes base) := by
  simp only [eqAsK, decide_eq_true_eq] at h
  rw [kDecomp_sound g p q r nodes target, kDecomp_sound g p q r nodes base, mkK_add, h.1, h.2]
def isHOf (nodes : Nat → SymNode) (hid a : Nat) : Bool :=
  match hid with | 0 => false | k + 1 => match nodes (k + 1) with | .H a' => decide (a' < k + 1 ∧ a' = a) | _ => false
theorem isHOf_sound (g p q r : Nat) (nodes : Nat → SymNode) {hid a : Nat} (h : isHOf nodes hid a = true) :
    denoteAt g p q r nodes hid = mkH p q r (denoteAt g p q r nodes a) := by
  cases hid with | zero => contradiction | succ k =>
    simp only [isHOf] at h; simp only [denoteAt]; cases hnd : nodes (k + 1) with
    | H a' => simp only [hnd, decide_eq_true_eq] at h; obtain ⟨ha', rfl⟩ := h; simp [ha'] | _ => simp [hnd] at h
def isPsiOf (nodes : Nat → SymNode) (pid b : Nat) : Bool :=
  match pid with | 0 => false | k + 1 => match nodes (k + 1) with | .Psi b' => decide (b' < k + 1 ∧ b' = b) | _ => false
theorem isPsiOf_sound (g p q r : Nat) (nodes : Nat → SymNode) {pid b : Nat} (h : isPsiOf nodes pid b = true) :
    denoteAt g p q r nodes pid = mkPsi q r (denoteAt g p q r nodes b) := by
  cases pid with | zero => contradiction | succ k =>
    simp only [isPsiOf] at h; simp only [denoteAt]; cases hnd : nodes (k + 1) with
    | Psi b' => simp only [hnd, decide_eq_true_eq] at h; obtain ⟨hb', rfl⟩ := h; simp [hb'] | _ => simp [hnd] at h
def isGNode (nodes : Nat → SymNode) (gid : Nat) : Bool :=
  match gid with | 0 => true | k + 1 => match nodes (k + 1) with | .G => true | _ => false
theorem isGNode_sound (g p q r : Nat) (nodes : Nat → SymNode) {gid : Nat} (h : isGNode nodes gid = true) :
    denoteAt g p q r nodes gid = mkG g p q r := by
  cases gid with | zero => rw [denoteAt] | succ k =>
    simp only [isGNode] at h; simp only [denoteAt]; cases hnd : nodes (k + 1) with | G => rfl | _ => simp [hnd] at h
def findHArg (nodes : Nat → SymNode) : Nat → Option Nat
  | 0 => none | k + 1 => match nodes (k + 1) with | .H a => if a < k + 1 then some a else none | _ => none
theorem findHArg_isHOf {nodes : Nat → SymNode} {hid a : Nat} (h : findHArg nodes hid = some a) : isHOf nodes hid a = true := by
  cases hid with | zero => simp [findHArg] at h | succ k =>
    simp only [findHArg] at h; unfold isHOf; cases hnd : nodes (k + 1) with
    | H a' => simp only [hnd] at h; split at h; simp_all; simp at h
    | G | Psi _ | K _ _ => simp [hnd] at h

def checkChain (steps : Nat → CertStep) (idx a cur : Nat) : Nat → List Nat → Option Nat
  | 0, [] => some cur
  | n + 1, j :: rest => if j < idx && (steps j).f == a && (steps j).x == cur then checkChain steps idx a (steps j).r n rest else none
  | _, _ => none
theorem checkChain_sound (g p q r : Nat) (nodes : Nat → SymNode) (steps : Nat → CertStep) (idx a res : Nat)
    (hprev : ∀ j < idx, BetaConv (app (denoteAt g p q r nodes (steps j).f) (denoteAt g p q r nodes (steps j).x)) (denoteAt g p q r nodes (steps j).r)) :
    ∀ k cur is, checkChain steps idx a cur k is = some res →
      BetaConv (appPow k (denoteAt g p q r nodes a) (denoteAt g p q r nodes cur)) (denoteAt g p q r nodes res)
  | 0, _, [], h => by simp only [checkChain, Option.some.injEq] at h; subst h; exact .refl _
  | n + 1, cur, j :: rest, h => by
    simp only [checkChain] at h; split at h
    · rename_i hc; simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc; obtain ⟨⟨hj, hf⟩, hx⟩ := hc
      have h1 := hprev j hj; rw [hf, hx] at h1
      have hrest := checkChain_sound g p q r nodes steps idx a res hprev n (steps j).r rest h
      have hpow : ∀ k y, appPow (k + 1) (denoteAt g p q r nodes a) y = appPow k (denoteAt g p q r nodes a) (app (denoteAt g p q r nodes a) y) :=
        fun k y => by induction k with | zero => rfl | succ _ ih => exact congrArg (app _) ih
      rw [hpow]; exact (appPow_congr n _ h1).trans hrest
    · contradiction
  | 0, _, _ :: _, h => by simp [checkChain] at h
  | _ + 1, _, [], h => by simp [checkChain] at h

def checkStep (g p q r : Nat) (nodes : Nat → SymNode) (krules : Nat → Option (Int × Nat))
    (steps : Nat → CertStep) (nNodes idx : Nat) : Bool :=
  let st := steps idx
  match st.rule with
  | .kRule => if st.f < nNodes then match krules st.f with
      | some (d, mm) => let (m, bx) := kDecomp nodes st.x; let (nr, br) := kDecomp nodes st.r
                        decide (mm ≤ m ∧ br = bx ∧ (nr : Int) = (m : Int) - d)
      | none => false else false
  | .gApp is => match is with
    | [] => false
    | j :: _ => if j < idx then isGNode nodes st.f && isHOf nodes (steps j).x st.x && (checkChain steps idx st.x (steps j).x g is == some st.r) else false
  | .hAppK is => match findHArg nodes st.f, is with
    | some a, j :: _ => if j < idx then eqAsK nodes st.x 1 (steps j).x && (checkChain steps idx a (steps j).x p is == some st.r) else false
    | _, _ => false
  | .hApp i0 is =>
    match findHArg nodes st.f with
    | none => false
    | some a => if i0 < idx then decide ((steps i0).f = st.x) && isPsiOf nodes (steps i0).x st.x && (checkChain steps idx a (steps i0).r p is == some st.r) else false
  | .psiApp i0 => if i0 < idx then isPsiOf nodes st.f (steps i0).f && eqAsK nodes (steps i0).x r st.x && eqAsK nodes st.r q (steps i0).r else false
  | .kApp => eqAsK nodes st.f 1 st.r
  | .psiKApp =>
    match st.f with
    | 0 => false
    | k + 1 => match nodes (k + 1) with
      | .Psi b => let (nb, bb) := kDecomp nodes b; let (nr, br) := kDecomp nodes st.r; decide (b < k + 1 ∧ 1 ≤ nb ∧ br = bb ∧ nr = q + nb - 1)
      | _ => false

theorem verifySteps_sound (g p q r : Nat) (hg : 0 < g) (nodes : Nat → SymNode) (pures : Nat → Bool)
    (krules : Nat → Option (Int × Nat)) (steps : Nat → CertStep) (nNodes nSteps : Nat)
    (hnodes : ∀ i < nNodes, checkNodeMeta p q r nodes pures krules i = true)
    (hsteps : ∀ idx < nSteps, checkStep g p q r nodes krules steps nNodes idx = true) :
    ∀ idx < nSteps, BetaConv (app (denoteAt g p q r nodes (steps idx).f) (denoteAt g p q r nodes (steps idx).x)) (denoteAt g p q r nodes (steps idx).r) := by
  intro idx; induction idx using Nat.strongRecOn with
  | ind idx ih =>
    intro hidx; have hc := hsteps idx hidx; unfold checkStep at hc
    have ihp : ∀ j < idx, BetaConv (app (denoteAt g p q r nodes (steps j).f) (denoteAt g p q r nodes (steps j).x)) (denoteAt g p q r nodes (steps j).r) :=
      fun j hj => ih j hj (Nat.lt_trans hj hidx)
    cases hrule : (steps idx).rule with
    | kRule =>
      simp only [hrule] at hc; split at hc
      · rename_i hf; cases hkr : krules (steps idx).f with
        | none => simp [hkr] at hc
        | some pa =>
          obtain ⟨d, mm⟩ := pa; simp only [hkr, decide_eq_true_eq] at hc; obtain ⟨hmm, hbx, hnr⟩ := hc
          obtain ⟨res, hres, hbc⟩ := krules_sound g p q r hg nodes pures krules nNodes hnodes (steps idx).f hf d mm hkr
            (kDecomp nodes (steps idx).x).1 (denoteAt g p q r nodes (kDecomp nodes (steps idx).x).2) (closed_denoteAt _ _ _ _ _ _) hmm
          rw [kDecomp_sound g p q r nodes (steps idx).x, kDecomp_sound g p q r nodes (steps idx).r, hbx, ← show res = (kDecomp nodes (steps idx).r).1 by omega]; exact hbc
      · contradiction
    | gApp is =>
      simp only [hrule] at hc; cases is with
      | nil => simp at hc
      | cons j rest =>
        simp only at hc; split at hc
        · simp only [Bool.and_eq_true, beq_iff_eq] at hc; obtain ⟨⟨hgN, hhN⟩, hch⟩ := hc
          rw [isGNode_sound g p q r nodes hgN]
          have s1 := termG_app_step g p q r (closed_denoteAt g p q r nodes (steps idx).x)
          rw [← isHOf_sound g p q r nodes hhN] at s1
          exact s1.trans (checkChain_sound g p q r nodes steps idx (steps idx).x (steps idx).r ihp g (steps j).x (j :: rest) hch)
        · contradiction
    | hAppK is =>
      simp only [hrule] at hc; cases hf : findHArg nodes (steps idx).f with
      | none => simp [hf] at hc
      | some a =>
        cases is with
        | nil => simp [hf] at hc
        | cons j rest =>
          simp only [hf] at hc; split at hc
          · simp only [Bool.and_eq_true, beq_iff_eq] at hc; obtain ⟨hk1, hch⟩ := hc
            rw [isHOf_sound g p q r nodes (findHArg_isHOf hf), eqAsK_sound g p q r nodes hk1]
            exact (mkH_app_k_step p q r (closed_denoteAt _ _ _ _ _ _) (closed_denoteAt _ _ _ _ _ _)).trans
              (checkChain_sound g p q r nodes steps idx a (steps idx).r ihp p (steps j).x (j :: rest) hch)
          · contradiction
    | hApp i0 is =>
      simp only [hrule] at hc; cases hf : findHArg nodes (steps idx).f with
      | none => simp [hf] at hc
      | some a =>
        simp only [hf] at hc; split at hc
        · rename_i h0; simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc; obtain ⟨⟨hf0, hp0⟩, hch⟩ := hc
          have ih0 := ihp i0 h0; rw [hf0] at ih0; rw [isHOf_sound g p q r nodes (findHArg_isHOf hf)]
          have s1 := mkH_app_step p q r (closed_denoteAt g p q r nodes a) (closed_denoteAt g p q r nodes (steps idx).x)
          rw [← isPsiOf_sound g p q r nodes hp0] at s1
          exact (s1.trans (appPow_congr p _ ih0)).trans (checkChain_sound g p q r nodes steps idx a (steps idx).r ihp p (steps i0).r is hch)
        · contradiction
    | psiApp i0 =>
      simp only [hrule] at hc; split at hc
      · rename_i h0; simp only [Bool.and_eq_true] at hc; obtain ⟨⟨hp, hkx⟩, hkr⟩ := hc
        rw [isPsiOf_sound g p q r nodes hp, eqAsK_sound g p q r nodes hkr]
        have s1 := mkPsi_app_step q r (closed_denoteAt g p q r nodes (steps i0).f) (closed_denoteAt g p q r nodes (steps idx).x)
        rw [← eqAsK_sound g p q r nodes hkx] at s1; exact s1.trans (mkK_betaConv q (ihp i0 h0))
      · contradiction
    | kApp => simp only [hrule] at hc; rw [eqAsK_sound g p q r nodes hc]; exact mkK_app_step 0 (closed_denoteAt g p q r nodes (steps idx).r)
    | psiKApp =>
      simp only [hrule] at hc; cases hn : (steps idx).f with
      | zero => simp [hn] at hc
      | succ k =>
        simp only [hn] at hc; simp only [denoteAt]; cases hnd : nodes (k + 1) with
        | Psi b =>
          simp only [hnd, decide_eq_true_eq] at hc; obtain ⟨hb, hnb, hbr, hnr⟩ := hc; simp only [hb, ↓reduceIte]
          have h1 := mkPsi_app_step q r (closed_denoteAt g p q r nodes b) (closed_denoteAt g p q r nodes (steps idx).x)
          rw [kDecomp_sound g p q r nodes b] at h1; rw [kDecomp_sound g p q r nodes (steps idx).r, hbr, hnr]
          obtain ⟨m, hm⟩ : ∃ m, (kDecomp nodes b).1 = m + 1 := ⟨(kDecomp nodes b).1 - 1, by omega⟩
          have h2 := mkK_betaConv q (mkK_app_step m (y := mkK r (denoteAt g p q r nodes (steps idx).x)) (closed_denoteAt g p q r nodes (kDecomp nodes b).2))
          rw [mkK_add] at h2; rw [hm] at h1 ⊢; rw [show q + (m + 1) - 1 = q + m by omega]
          rw [kDecomp_sound g p q r nodes b, hm]; exact h1.trans h2
        | G | H _ | K _ _ => simp [hnd] at hc

def parseNatChars : List Char → Nat → Option Nat
  | [], acc => some acc | c :: cs, acc => if '0' ≤ c && c ≤ '9' then parseNatChars cs (acc * 10 + (c.toNat - '0'.toNat)) else none
def parseNatCs : List Char → Option Nat | [] => none | cs => parseNatChars cs 0
def parseNatS (s : String) : Option Nat := parseNatCs s.toList
def splitChar (sep : Char) (cs : List Char) : List (List Char) :=
  let rec go (cur : List Char) : List Char → List (List Char)
    | [] => [cur.reverse] | c :: rest => if c == sep then cur.reverse :: go [] rest else go (c :: cur) rest
  go [] cs
def parseNodeCs : List Char → Option SymNode
  | ['G'] => some .G | 'H' :: cs => SymNode.H <$> parseNatCs cs | 'P' :: cs => SymNode.Psi <$> parseNatCs cs
  | 'K' :: cs => match splitChar ':' cs with | [nCs, xCs] => return .K (← parseNatCs nCs) (← parseNatCs xCs) | _ => none
  | _ => none
def parseStepCs : List Char → Option CertStep
  | tag :: cs => do
    let parts ← (splitChar ',' cs).mapM parseNatCs
    match tag, parts with
    | 'K', [f, x, r] => return ⟨f, x, r, .kRule⟩ | 'G', f :: x :: r :: is => return ⟨f, x, r, .gApp is⟩
    | 'A', f :: x :: r :: is => return ⟨f, x, r, .hAppK is⟩ | 'H', f :: x :: r :: i0 :: is => return ⟨f, x, r, .hApp i0 is⟩
    | 'P', [f, x, r, i0] => return ⟨f, x, r, .psiApp i0⟩ | 'D', [f, x, r] => return ⟨f, x, r, .kApp⟩
    | 'V', [f, x, r] => return ⟨f, x, r, .psiKApp⟩ | _, _ => none
  | _ => none
def splitPipe : List String → Option (List String × List String)
  | [] => none
  | "|" :: rest => some ([], rest)
  | s :: rest => match splitPipe rest with | some (a, b) => some (s :: a, b) | none => none
def parseNodesAndMeta (p q r depth : Nat) (chunks : List String) :
    Option (Nat × BinMap SymNode × BinMap Bool × BinMap (Option (Int × Nat))) :=
  chunks.foldlM (fun st s => do
    let xs ← (splitChar ';' s.toList).mapM parseNodeCs
    return xs.foldl (fun (i, nm, pm, km) nd =>
      let (pv, kv) := match i, nd with
        | 0, _ | _, .G => (true, some (1, 1)) | _, .H a => (pm.get a, expH p (km.get a))
        | _, .Psi b => (pm.get b, expPsi q r (km.get b)) | _, .K _ _ => (false, none)
      (i + 1, nm.set .G i nd depth, pm.set false i pv depth, km.set none i kv depth)) st)
    (0, .leaf .G, .leaf false, .leaf none)
def parseStepsTrie (depth : Nat) (chunks : List String) : Option (Nat × BinMap CertStep) :=
  let d : CertStep := ⟨0, 0, 0, .kRule⟩
  chunks.foldlM (fun st s => do
    let xs ← (splitChar ';' s.toList).mapM parseStepCs
    return xs.foldl (fun (i, m) v => (i + 1, m.set d i v depth)) st) (0, .leaf d)
def natLog2 (n : Nat) : Nat :=
  let rec go : Nat → Nat → Nat → Nat | 0, _, acc => acc | f + 1, v, acc => if v ≤ 1 then acc else go f ((v + 1) / 2) (acc + 1)
  go 20 n 1
structure KAlgCert where
  mode : Nat
  g : Nat
  p : Nat
  q : Nat
  r : Nat
  nNodes : Nat
  nSteps : Nat
  rootStep : Nat
  nodes : BinMap SymNode
  pures : BinMap Bool
  krules : BinMap (Option (Int × Nat))
  steps : BinMap CertStep

def parseKAlgPayload : List String → Option KAlgCert
  | modeS :: gS :: pS :: qS :: rS :: nnS :: nsS :: rsS :: rest => do
    let mode ← parseNatS modeS; let g ← parseNatS gS; let p ← parseNatS pS; let q ← parseNatS qS; let r ← parseNatS rS
    let nNodes ← parseNatS nnS; let nSteps ← parseNatS nsS; let rootStep ← parseNatS rsS
    guard (mode ≤ 1 && 0 < g && 0 < nNodes && nNodes ≤ 65536 && nSteps ≤ 65536 && rootStep < nSteps)
    let (nChunks, sChunks) ← splitPipe rest
    let (cntN, nm, pm, km) ← parseNodesAndMeta p q r (natLog2 nNodes) nChunks
    let (cntS, sm) ← parseStepsTrie (natLog2 nSteps) sChunks
    guard (cntN == nNodes && cntS == nSteps)
    return ⟨mode, g, p, q, r, nNodes, nSteps, rootStep, nm, pm, km, sm⟩
  | _ => none

def verifyKAlgCert (bits : String) (c : KAlgCert) : Bool :=
  match DecoratedChurch.parseBlc bits with
  | some t =>
    decide (c.mode ≤ 1 ∧ 0 < c.g ∧ 0 < c.nNodes ∧ c.rootStep < c.nSteps) && (t == mkRoot c.mode c.g c.p c.q c.r) &&
    allUpto (checkNodeMeta c.p c.q c.r c.nodes.get c.pures.get c.krules.get) c.nNodes &&
    allUpto (checkStep c.g c.p c.q c.r c.nodes.get c.krules.get c.steps.get c.nNodes) c.nSteps &&
    let st := c.steps.get c.rootStep
    decide (st.f = 0 ∧ st.x = 0) && hasNFNode c.nodes.get c.pures.get c.nNodes st.r
  | none => false

theorem verifyKAlgCert_sound {bits : String} {c : KAlgCert} (h : verifyKAlgCert bits c = true) :
    ∃ t, DecoratedChurch.parseBlc bits = some t ∧ HasNormalForm t := by
  unfold verifyKAlgCert at h; cases eb : DecoratedChurch.parseBlc bits with | none => simp [eb] at h | some t =>
    simp only [eb, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨⟨_, hg, _, hrt⟩, ht⟩, hnodes⟩, hsteps⟩, hfx, hnf⟩ := h
    have hnodes' := fun i hi => allUpto_sound _ c.nNodes hnodes i hi
    have hsteps' := fun i hi => allUpto_sound _ c.nSteps hsteps i hi
    have hconv := verifySteps_sound c.g c.p c.q c.r hg c.nodes.get c.pures.get c.krules.get c.steps.get c.nNodes c.nSteps hnodes' hsteps' c.rootStep hrt
    have hnf' := hasNFNode_sound c.g c.p c.q c.r hg c.nodes.get c.pures.get c.krules.get c.nNodes hnodes' hnf
    rw [hfx.1, hfx.2, denoteAt] at hconv; refine ⟨t, rfl, ?_⟩; rw [ht]; unfold mkRoot
    by_cases hm : c.mode == 0
    · simp only [hm, ↓reduceIte]; exact ((BetaConv.of_steps (.next .root (by simp [subst]; exact .refl))).trans hconv).hasNormalForm_iff.mpr hnf'
    · simp only [hm]; exact hconv.hasNormalForm_iff.mpr hnf'

def verifyBlcKAlg (bits : String) (payload : List String) : Bool :=
  match parseKAlgPayload payload with | some c => verifyKAlgCert bits c | none => false

theorem verifyBlcKAlg_sound {bits : String} {payload : List String} (h : verifyBlcKAlg bits payload = true) :
    ∃ t, DecoratedChurch.parseBlc bits = some t ∧ HasNormalForm t := by
  unfold verifyBlcKAlg at h; cases ep : parseKAlgPayload payload with
  | none => simp [ep] at h | some c => rw [ep] at h; exact verifyKAlgCert_sound h

def verifyBlcKAlgLine : List String → Bool | "BKAlg" :: bits :: payload => verifyBlcKAlg bits payload | _ => false
theorem verifyBlcKAlgLine_sound {args : List String} (h : verifyBlcKAlgLine args = true) :
    ∃ bits payload t, args = "BKAlg" :: bits :: payload ∧ DecoratedChurch.parseBlc bits = some t ∧ HasNormalForm t := by
  unfold verifyBlcKAlgLine at h; split at h
  · rename_i bits payload; obtain ⟨t, ht, hnf⟩ := verifyBlcKAlg_sound h; exact ⟨bits, payload, t, rfl, ht, hnf⟩
  · cases h
end Limb.Theory.KAlgebraNorm
