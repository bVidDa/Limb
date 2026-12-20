import Theory.DecoratedChurch
import Theory.IsolatedPump
import Theory.TauMarks
import Theory.HoleReturn
import Theory.WordMachines
import Theory.ExponentStack
import Theory.EndoClasses
import Theory.BohmLoop
import Theory.DemandNorm
import Theory.PreTrap
import Theory.CounterLoop
import Theory.SystemF
import Theory.KrivineParam
import Theory.CounterLoopIndPeel
import Theory.EtaPostpone

/-!
Limb v1.2.1 BLC certificate extension (`BlcVerifyExt`).

Exports unified proof-carrying verifiers for the v1.2.x BLC tags:
- Divergence (`verifyAtomDivV12`): `BIP` (IsolatedPump), `BTM` (TauMarks),
  `BHR` (HoleReturn), `BWM` (WordMachines: `RB`/`FC`/`TL`/`RS`/`UP`/`DC`),
  `BBL` (BohmLoop: `IF`/`IF2`/`RB1A`/`RB1B`/`PL`/`MPL`),
  `BPT` (PreTrap), `BCL` (CounterLoop: `S1`/`S2` + IndPeel `S4C`/`S4D`/`S4E`),
  `BKP` (KrivineParam).
- Divergence wrapper (`verifyBlcEta`): `BEta` (pure-β Barendregt η-postponement).
- Normalization (`verifyNormV12`): `BExp` (ExponentStack), `BEndo` (EndoClasses v4),
  `BDem` (DemandNorm), `BSF` (SystemF / F_omega).

Wired into `BlcVerify.lean` so `verifyAtomDiv`, `BW`/`BLI L`/`BEta` wrappers,
`verifyBlcLine`, `auditBlc`, and `BlcParallel.lean` support all 33 BLC tags seamlessly.
Zero `sorry`, zero `axiom`, zero `partial`, standard Lean axioms only.
-/
namespace Limb.BlcVerifyExt
open Limb.Trap Limb.Theory.DecoratedChurch

/-- Proof-carrying verifier for all 7 v1.2.0 atomic divergence tags (`BIP`, `BTM`, `BHR`, `BWM`, `BBL`, `BPT`, `BCL`). -/
def verifyAtomDivV12 (tokens : List String) :
    Option (Σ bits : String, { t : Term // parseBlc bits = some t ∧ ¬ HasNormalForm t }) :=
  match tokens with
  | ["BIP", bits, startS, periodS, growthS] => do
    let start ← startS.toNat?
    let period ← periodS.toNat?
    let growth ← growthS.toNat?
    match e : parseBlc bits with
    | none => none
    | some t =>
      if h : Limb.Theory.IsolatedPump.verifyIsoPump t start period growth = true then
        some ⟨bits, ⟨t, e, Limb.Theory.IsolatedPump.verifyIsoPump_sound h⟩⟩
      else none
  | "BTM" :: mode :: bits :: rest =>
    if h : Limb.Theory.TauMarks.verifyBlcTauMarks bits mode rest = true then
      match e : parseBlc bits with
      | none => none
      | some t =>
        some ⟨bits, ⟨t, e, by
          obtain ⟨t', ht', hd⟩ := Limb.Theory.TauMarks.verifyBlcTauMarks_sound h
          exact (Option.some.inj (ht'.symm.trans e)) ▸ hd⟩⟩
    else none
  | ["BHR", bits, preStr, periodStr, patStr] =>
    match e : parseBlc bits with
    | none => none
    | some t =>
      match Limb.Theory.HoleReturn.verifyHoleReturnTerm t [preStr, periodStr, patStr] with
      | some ⟨h⟩ => some ⟨bits, ⟨t, e, h⟩⟩
      | none => none
  | "BWM" :: mode :: bits :: params =>
    match e : parseBlc bits with
    | none => none
    | some t =>
      if h : Limb.Theory.WordMachines.verifyWordMachine mode t params = true then
        some ⟨bits, ⟨t, e, Limb.Theory.WordMachines.verifyWordMachine_sound h⟩⟩
      else none
  | "BBL" :: mode :: bits :: params =>
    match e : parseBlc bits with
    | none => none
    | some t =>
      if h : Limb.Theory.BohmLoop.verifyBohmLoopTerm mode t params = true then
        some ⟨bits, ⟨t, e, Limb.Theory.BohmLoop.verifyBohmLoopTerm_sound h⟩⟩
      else none
  | "BPT" :: bits :: rest =>
    match e : parseBlc bits with
    | none => none
    | some t =>
      if h : Limb.Theory.PreTrap.verifyPreTrapTerm t rest = true then
        some ⟨bits, ⟨t, e, Limb.Theory.PreTrap.verifyPreTrapTerm_sound h⟩⟩
      else none
  | "BCL" :: mode :: bits :: rest =>
    match e : parseBlc bits with
    | none => none
    | some t =>
      if h : Limb.Theory.CounterLoop.verifyCounterLoopTerm mode t rest = true then
        some ⟨bits, ⟨t, e, Limb.Theory.CounterLoop.verifyCounterLoopTerm_sound h⟩⟩
      else if h2 : Limb.Theory.CounterLoop.IndPeel.verifyIndPeelTerm mode t rest = true then
        some ⟨bits, ⟨t, e, Limb.Theory.CounterLoop.IndPeel.verifyIndPeelTerm_sound h2⟩⟩
      else none
  | "BKP" :: bits :: rest =>
    match e : parseBlc bits with
    | none => none
    | some t =>
      if h : Limb.Theory.KrivineParam.verifyKrivineParamTerm t rest = true then
        some ⟨bits, ⟨t, e, Limb.Theory.KrivineParam.verifyKrivineParamTerm_sound h⟩⟩
      else none
  | _ => none

/-- Proof-carrying verifier for the pure-β `BEta <bits> <pre_k> <inner_div_cert>` wrapper. -/
def verifyBlcEta (bits preKS : String)
    (innerRes : Option (Σ b : String, { u : Term // parseBlc b = some u ∧ ¬ HasNormalForm u })) :
    Option (PLift (∃ t, parseBlc bits = some t ∧ ¬ HasNormalForm t)) := do
  let preK ← preKS.toNat?
  guard (preK ≤ 64)
  match e : parseBlc bits with
  | none => none
  | some t =>
    let ⟨_, ⟨u, _, hdiv⟩⟩ ← innerRes
    if h : Limb.Theory.EtaPostpone.verifyEtaPrefix preK t u = true then
      return ⟨t, e, Limb.Theory.EtaPostpone.verifyEtaPrefix_div h hdiv⟩
    else none

theorem blcEtaVerified {bits preKS innerRes}
    (h : (verifyBlcEta bits preKS innerRes).isSome = true) :
    ∃ t, parseBlc bits = some t ∧ ¬ HasNormalForm t := by
  cases e : verifyBlcEta bits preKS innerRes with
  | none => rw [e] at h; contradiction
  | some res => exact res.down

theorem verifyAtomDivV12_sound {tokens : List String} {bits : String}
    (h : (verifyAtomDivV12 tokens).map Sigma.fst = some bits) :
    ∃ t, parseBlc bits = some t ∧ ¬ HasNormalForm t := by
  cases hv : verifyAtomDivV12 tokens with
  | none => simp [hv] at h
  | some res =>
    simp [hv] at h
    subst h
    exact ⟨res.2.val, res.2.property.1, res.2.property.2⟩

/-- Proof-carrying verifier for the 4 v1.2.0 normalization tags (`BExp`, `BEndo`, `BDem`, `BSF`). -/
def verifyNormV12 (tokens : List String) :
    Option (Σ bits : String, { t : Term // parseBlc bits = some t ∧ HasNormalForm t }) :=
  match tokens with
  | ["BExp", bits, cutS] => do
    let cut ← cutS.toNat?
    if h : Limb.Theory.ExponentStack.verifyBlcExpStack bits cut = true then
      match e : parseBlc bits with
      | none => none
      | some t =>
        some ⟨bits, ⟨t, e, by
          obtain ⟨t', ht', hn⟩ := Limb.Theory.ExponentStack.verifyBlcExpStack_sound h
          exact (Option.some.inj (ht'.symm.trans e)) ▸ hn⟩⟩
    else none
  | "BEndo" :: bits :: payload =>
    if h : Limb.Theory.EndoClasses.verifyBlcEndo bits payload = true then
      match e : parseBlc bits with
      | none => none
      | some t =>
        some ⟨bits, ⟨t, e, by
          obtain ⟨t', ht', hn⟩ := Limb.Theory.EndoClasses.verifyBlcEndo_sound h
          exact (Option.some.inj (ht'.symm.trans e)) ▸ hn⟩⟩
    else none
  | ["BDem", bits, fuelS] => do
    let fuel ← fuelS.toNat?
    if h : Limb.Theory.DemandNorm.verifyBlcDemand bits fuel = true then
      match e : parseBlc bits with
      | none => none
      | some t =>
        some ⟨bits, ⟨t, e, by
          obtain ⟨t', ht', hn⟩ := Limb.Theory.DemandNorm.verifyBlcDemand_sound h
          exact (Option.some.inj (ht'.symm.trans e)) ▸ hn⟩⟩
    else none
  | ["BSF", bits, kS, fuelS, poolStr, derivStr] => do
    let k ← kS.toNat?
    let fuel ← fuelS.toNat?
    if h : Limb.Theory.SystemF.verifyBlcSystemF bits k fuel poolStr derivStr = true then
      match e : parseBlc bits with
      | none => none
      | some t =>
        some ⟨bits, ⟨t, e, by
          obtain ⟨t', ht', hn⟩ := Limb.Theory.SystemF.verifyBlcSystemF_sound h
          exact (Option.some.inj (ht'.symm.trans e)) ▸ hn⟩⟩
    else none
  | _ => none

theorem verifyNormV12_sound {tokens : List String} {bits : String}
    (h : (verifyNormV12 tokens).map Sigma.fst = some bits) :
    ∃ t, parseBlc bits = some t ∧ HasNormalForm t := by
  cases hv : verifyNormV12 tokens with
  | none => simp [hv] at h
  | some res =>
    simp [hv] at h
    subst h
    exact ⟨res.2.val, res.2.property.1, res.2.property.2⟩

-- ============================================================================
-- Positive & Negative `#guard` checks across all 11 v1.2.0 BLC tags
-- ============================================================================

-- 1. BIP (IsolatedPump): BLC 44 Row 5 (LID 239162577) positive; `I` & wrong growth negative
#guard (verifyAtomDivV12
  ["BIP", "01000101101010000110011000000001111100110110", "79458", "35698", "2087"]).isSome == true
#guard (verifyAtomDivV12 ["BIP", "0010", "0", "1", "0"]).isNone == true
#guard (verifyAtomDivV12
  ["BIP", "01000101101010000110011000000001111100110110", "79458", "35698", "2088"]).isNone == true

-- 2. BTM (TauMarks): BLC 44 Row 12 (LID 262326393) positive; `I` & bad path negative
#guard
  let r12Path := "0,0,0,0,0,0,1,0,0,0,0,0,0,1,0,0,0,0,1,0,0,0,0,3,0,1,1,0,0,0,0,1,0,1,0,0,0,0,1,0,0,0,0,0,1,0,0,0,0,1,0,1,0,0,0,0,1,0,0,0,0,0,1,0,0,0,0,1,0,0,0"
  (verifyAtomDivV12
    ["BTM", "C", "01000110100001100110000111000000111001111010", "r", "r", "rev", "-", "8", "53", r12Path]).isSome == true &&
  (verifyAtomDivV12 ["BTM", "C", "0010", "-", "r", "rev", "-", "8", "53", r12Path]).isNone == true &&
  (verifyAtomDivV12
    ["BTM", "C", "01000110100001100110000111000000111001111010", "r", "r", "rev", "-", "8", "53", "0,0"]).isNone == true

-- 3. BHR (HoleReturn): BLC 45 Row 50 positive; `I` & `c2 c2` negative
#guard (verifyAtomDivV12
  ["BHR", "010001101000011000010111000000111001111010110", "2", "18", "0:1:18,16.0"]).isSome == true
#guard (verifyAtomDivV12 ["BHR", "0010", "-", "1", "0:0:h"]).isNone == true
#guard (verifyAtomDivV12 ["BHR", "0100000111001110100000011100111010", "-", "1", "0:0:h"]).isNone == true

-- 4. BWM (WordMachines): all 6 modes (RB, UP, FC, TL, DC, RS) positive; `I` negative
#guard
  (verifyAtomDivV12 ["BWM", "RB", "00010001101000010110000101110001100111010110", "1", "1", "1", "0", "1", "1"]).isSome == true &&
  (verifyAtomDivV12 ["BWM", "UP", "01000101101010000001011000011100111000110110", "1", "2", "1",
    "PKPPKKKKKKKKKKKKKKKi", "PKPPKKKKKKKK", "R:?=i;?,PKKKKKKKK?=KKKKKKi"]).isSome == true &&
  (verifyAtomDivV12 ["BWM", "FC", "01000101101010000110000001111001100111000110", "L", "1", "1", "2"]).isSome == true &&
  (verifyAtomDivV12 ["BWM", "TL", "01000110011010000101100000000111110011101010", "1", "1", "3"]).isSome == true &&
  (verifyAtomDivV12 ["BWM", "DC", "01000110011010000110000001111001100110001110", "1", "1", "2", "65", "6", "22"]).isSome == true &&
  (verifyAtomDivV12 ["BWM", "RS", "01000110100001011000011100000011110011101010", "1", "-", "1", "1"]).isSome == true &&
  (verifyAtomDivV12 ["BWM", "FC", "0010", "L", "1", "1", "2"]).isNone == true &&
  (verifyAtomDivV12 ["BWM", "DC", "0010", "1", "1", "2", "65", "6", "22"]).isNone == true

-- 5. BExp (ExponentStack): BLC 44 Row 11 positive; Omega negative
#guard (verifyNormV12 ["BExp", "01000110100001100110000001100001011110101110", "7"]).isSome == true
#guard (verifyNormV12 ["BExp", "010001101000011010", "7"]).isNone == true

-- 6. BEndo (EndoClasses): Sink-Collapse & 45b `H H K` positive; Omega negative
#guard (verifyNormV12
  ("BEndo 0001000111010000111010 8 N S A R 1 1 R 3 1 R 3 3 L 0111010 1 1 L 01000111010000111010 0 15 nb 1 nb 2 nb 3 nb 4 nb 5 ss 1 3 1 1 ss 1 4 3 1 sr 3 sg 4 5 3 1 3 3 as 1 2 al 6 2 1 a 1 v 1 v 0 sc 6 2 1 as 1 1 al 7 1 1 a 1 s 1 l 6 s 1 l 6 nl 7 1 1 7 l 7".splitOn " ")).isSome == true
#guard (verifyNormV12
  ("BEndo 010001101000011010 2 N S 1 nb 1 1 l 1".splitOn " ")).isNone == true

-- 7. BBL (BohmLoop): IF, IF2, RB1A, RB1B, PL, MPL positive; `I` & `c2 c2` negative
#guard
  (verifyAtomDivV12 ["BBL", "IF", "01000101101010000110000001111001111001111000110", "1", "1", "2"]).isSome == true &&
  (verifyAtomDivV12 ["BBL", "IF2", "01000101101010000110000001111001111000011110001110", "1", "1", "1"]).isSome == true &&
  (verifyAtomDivV12 ["BBL", "IF2", "01000110011010000110000001111001111000011110001110", "1", "1", "1"]).isSome == true &&
  (verifyAtomDivV12 ["BBL", "RB1A", "00010001101000010110000101110001100111010110", "1", "1", "1", "0", "1", "1"]).isSome == true &&
  (verifyAtomDivV12 ["BBL", "RB1B", "000100011010000110000101011100011001110101110", "1", "1", "1", "1", "1"]).isSome == true &&
  (verifyAtomDivV12 ["BBL", "PL", "00010000000111100111100001111100111100111010010001000000011110011110000111110011110011101001000001000100000001111001111000011111001111001110100100000001111001111000011111001111001110101001110101001000000011110011101010", "11", "100", "50"]).isSome == true &&
  (verifyAtomDivV12 ["BBL", "MPL", "0100011010000110000111000000111100111100111010", "1", "5", "-", "1", "13", "0", "15",
    "01000000011110011110011110011110000111110011111001111100111110011110011110011101001000000011110011110011110011110000111110011111001111100111110011110011110011101010"]).isSome == true &&
  (verifyAtomDivV12 ["BBL", "IF", "0010", "1", "1", "2"]).isNone == true &&
  (verifyAtomDivV12 ["BBL", "IF2", "0010", "1", "1", "1"]).isNone == true &&
  (verifyAtomDivV12 ["BBL", "IF", "0100000111001110100000011100111010", "1", "1", "2"]).isNone == true &&
  (verifyAtomDivV12 ["BBL", "RB1B", "0010", "1", "1", "1", "1", "1"]).isNone == true &&
  (verifyAtomDivV12 ["BBL", "MPL", "0010", "0", "0", "-", "1", "8", "0", "9",
    "01000000011110011110000111110011110011101001000000011110011110000111110011110011101010"]).isNone == true

-- 8. BDem (DemandNorm): open46#10 positive; Omega & BLC45 div negative
#guard (verifyNormV12 ["BDem", "0100010110100110100000011100111001011100011010", "10000"]).isSome == true
#guard (verifyNormV12 ["BDem", "010001101000011010", "1000"]).isNone == true
#guard (verifyNormV12 ["BDem", "010001101000011000010111000000111001111010110", "5000"]).isNone == true

-- 9. BPT (PreTrap): LID 523137321 & o46#11 (non-flat preorder) positive; `I` & `c2 c2` negative
#guard
  (verifyAtomDivV12 ["BPT", "01000110100001100001110000001111100111001111010", "0", "-", "4", "-", "0000424244044042222444444"]).isSome == true &&
  (verifyAtomDivV12 ["BPT", "0100010110101000000111001011010000101100010110", "0", "-", "5", "1:2,1:4", "000005000025000055011315000125555555"]).isSome == true &&
  (verifyAtomDivV12 ["BPT", "0010", "0", "-", "4", "-", "0000424244044042222444444"]).isNone == true &&
  (verifyAtomDivV12 ["BPT", "0100000111001110100000011100111010", "0", "-", "4", "-", "0000424244044042222444444"]).isNone == true

-- 10. BCL (CounterLoop): S1 (LID 699505641) & S2 (B46_06) positive; `I` & LID 558284841 negative
#guard
  (verifyAtomDivV12 ["BCL", "S1", "010001101000010101100000101000000101101101110", "0", "0", "1", "0", "1", "0", "4", "5", "00000101101101110", "00010101100000101000000101101101110", "0010", "010001010110000010100000010110110111010", "01011000001010", "00000101101101110", "110"]).isSome == true &&
  (verifyAtomDivV12 ["BCL", "S2", "0100010110100000110000001010111010110000110110", "7", "0", "2", "000110110", "0,0,000001010111010110000110110;1,1,000001010111010110000110110;2,1,0000110", "H:2:2:A=0+0|A=1+0|A=0+0|A=1+1;P:1:1;H:2:2:A=0+0|A=1+0|A=0+0|A=1+1;P:1:0;H:2:2:A=0+0;P:0:1;H:2:2:A=0+0|A=1+0|A=0+0|A=1+1;P:1:1;H:2:2:A=0+0|A=1+0|A=0+0|A=1+1;P:1:1;H:2:2:A=0+0"]).isSome == true &&
  (verifyAtomDivV12 ["BCL", "S1", "0010", "0", "0", "1", "0", "1", "0", "4", "5", "00000101101101110", "00010101100000101000000101101101110", "0010", "010001010110000010100000010110110111010", "01011000001010", "00000101101101110", "110"]).isNone == true &&
  (verifyAtomDivV12 ["BCL", "S2", "010001101000011000011100111001100000011110001110", "7", "0", "2", "000110110", "0,0,000001010111010110000110110;1,1,000001010111010110000110110;2,1,0000110", "H:2:2:A=0+0|A=1+0|A=0+0|A=1+1;P:1:1;H:2:2:A=0+0|A=1+0|A=0+0|A=1+1;P:1:0;H:2:2:A=0+0;P:0:1;H:2:2:A=0+0|A=1+0|A=0+0|A=1+1;P:1:1;H:2:2:A=0+0|A=1+0|A=0+0|A=1+1;P:1:1;H:2:2:A=0+0"]).isNone == true

-- 11. BSF (SystemF / F_omega): Fc2_Fc2_36b & LID 421127865 positive; Omega & H H negative
#guard
  (verifyNormV12 ["BSF", "010001101000010110000001110011101010", "1", "10",
    "v0,0>0,L*:1,@2:0,3>3,!*:4,5>5",
    "a,l6,a,I5,a,v,T*,l3,l0,a,v,a,v,v,v,l5,a,a,I5,v,l5,T*,l3,a,I0,v,a,I0,v,v,v"]).isSome == true &&
  (verifyNormV12 ["BSF", "01000110100001100110000001100001011110101110", "3", "10",
    "v1,v0,0>1,2>1,!*:3,L*:4,@5:1,1>6,L*:7,@8:1,@8:9,@5:10,!*:11,@8:10,@8:13,@8:14,@8:15,16>11,!*:17,@5:18,@8:0,@8:20,21>1,22>1,!*:23,@5:13,20>1,v2,27>1,28>1,!*:29,18>1,31>1,!*:32,14>11,!*:34,35>1",
    "T*,a,a,l12,l19,a,I24,v,l18,a,I24,a,I25,I15,v,I9,v,I24,I1,v,T*,a,I9,T*,l9,T*,l26,a,v,l0,a,I30,a,v,v,v,l9,T*,l26,a,v,l0,a,I30,a,v,v,v,a,I33,a,l12,T*,l36,a,v,T*,l14,a,I24,a,I25,I9,v,v,I24,I1,v,T*,a,I9,T*,l9,T*,l26,a,v,l0,a,I30,a,v,v,v,l9,T*,l26,a,v,l0,a,I30,a,v,v,v,l35,T*,l31,a,v,T*,l16,a,I24,a,I10,v,v,I1,v"]).isSome == true &&
  (verifyNormV12 ["BSF", "010001101000011010", "0", "8", "o,v0,1>1,!*:2", "a,l0,a,v,v,l0,a,v,v"]).isNone == true &&
  (verifyNormV12 ["BSF", "0100000111001110000111100001111001110100000011100111000011110000111100111010", "0", "8", "o", "a,l0,v,l0,v"]).isNone == true

-- 12. v1.2.1 additions: BKP (KrivineParam), BCL S4C/S4D/S4E (IndPeel), BEndo v4 (ClsUnion)
#guard
  (verifyAtomDivV12 ("BKP 010001100011000010110100001011011000000111011110 1 0001011011000000111011110 1 w 0 1 0 c 0000010110100001011011000000111011110 1 s w 0 1 0 c 0000010110100001011011000000111011110 c 0000010110100001011011000000111011110 1 s c 0000010110100001011011000000111011110 0 0 12 UW B UW B IH 0 B B B B B B IH 0 W 1 B 0 0 c 00010110100001011011000000111011110 1 s w 0 1 0 c 0000010110100001011011000000111011110 3 B AL 0 1 0 0 B 1 1 0".splitOn " ")).isSome == true &&
  (verifyAtomDivV12 ["BCL", "S4C", "0100011000110000101100110100001100101101100010", "1", "2", "1", "1", "3", "34", "1", "1", "4", "1", "4", "59", "1", "1", "000101100110100001100101101100010", "00000101100110100001100101101100010", "0010", "00011001011000100010", "0001100101101100010"]).isSome == true &&
  (verifyAtomDivV12 ["BCL", "S4D", "010001101000011000010101011000110001110001010", "1", "1", "2", "2", "1", "5", "2", "9", "00011000010101011000110001110001010", "0010", "00010101011000110001110001010"]).isSome == true &&
  (verifyAtomDivV12 ["BCL", "S4E", "010001011000001010000101101000010110011011010", "1", "1", "1", "1", "3", "3", "1", "1", "000101101000010110011011010", "000010", "0010", "00010110011011010"]).isSome == true &&
  (verifyAtomDivV12 ["BKP", "0010", "0", "0", "K", "0", "0", "0", "c", "0010", "0", "0", "1", "0", "0"]).isNone == true &&
  (verifyAtomDivV12 ["BCL", "S4D", "0010", "1", "1", "2", "2", "1", "5", "2", "9", "00011000010101011000110001110001010", "0010", "00010101011000110001110001010"]).isNone == true

end Limb.BlcVerifyExt
