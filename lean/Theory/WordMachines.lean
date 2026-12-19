import Theory.WordMachinesCore
import Theory.WordMachinesTL
import Theory.WordMachinesRS
import Theory.WordMachinesUP
import Theory.WordMachinesDC

/-!
Unified WordMachines verifier (`BWM`) combining all 6 weak-head / word-machine divergence
sub-verifiers so `BLC 4..=44` closes cleanly from 13 open terms down to 1 (`273275001`):
- `DC` (DemandCycle, Note 49; BLC 44 Row 7 = LID 274586193)
- `FC` (ForcingChain, Note 48; BLC 44 Rows 3 & 8 = LIDs 358566945 & 358566993)
- `UP` (UnaryPump, Note 47; BLC 44 Row 2)
- `TL` (ThreeLayers, Note 42; bounded single-target scheme slated for future generalization; Row 6)
- `RS` (Restart, Note 45; bounded single-target scheme slated for future generalization; Row 10)
- `RB` (RigidBranch, Note 51; bounded single-target scheme slated for future generalization; Row 1)

Wire tag format (`BlcVerifyExt.lean` integration):
- `BWM RB <bits> <nl> <cut> <outer> <rigid> <inner> <pop>`
- `BWM FC <bits> <L|R> <cut> <outer> <inner>`
- `BWM TL <bits> <cut> <outer> <inner>`
- `BWM RS <bits> <cut> <site> <outer> <inner>`
- `BWM UP <bits> <cut> <outer> <inner> <seed> <block> <facts>`
- `BWM DC <bits> <cut> <outer> <inner> <prefN> <startI> <endJ>`

Zero `sorry`, zero `axiom`, zero `partial`, zero `native_decide`, standard Lean axioms only.
-/
namespace Limb.Theory.WordMachines
open Limb.Trap Limb.Verify
open Limb.Theory.DecoratedChurch (parseBlc)

def verifyWordMachine (mode : String) (t : Term) (params : List String) : Bool :=
  match mode, params with
  | "RB", [nlS, cutS, outS, rigS, inS, popS] =>
    match nlS.toNat?, cutS.toNat?, outS.toNat?, rigS.toNat?, inS.toNat?, popS.toNat? with
    | some nl, some cut, some outer, some rigid, some inner, some pop =>
      RB.verifyRB t nl cut outer rigid inner pop
    | _, _, _, _, _, _ => false
  | "FC", [dirS, cutS, outS, inS] =>
    match (if dirS == "L" then some true else if dirS == "R" then some false else none),
          cutS.toNat?, outS.toNat?, inS.toNat? with
    | some isLeft, some cut, some outer, some inner =>
      FC.verifyFC t isLeft cut outer inner
    | _, _, _, _ => false
  | "TL", [cutS, outS, inS] =>
    match cutS.toNat?, outS.toNat?, inS.toNat? with
    | some cut, some outer, some inner => TL.verifyTL t cut outer inner
    | _, _, _ => false
  | "RS", [cutS, siteS, outS, inS] =>
    match cutS.toNat?, RS.parseSitePath siteS, outS.toNat?, inS.toNat? with
    | some cut, some site, some outer, some inner => RS.verifyRS t cut site outer inner
    | _, _, _, _ => false
  | "UP", [cutS, outS, inS, seedS, blockS, factsS] =>
    match cutS.toNat?, outS.toNat?, inS.toNat? with
    | some cut, some outer, some inner => UP.verifyUP t cut outer inner seedS blockS factsS
    | _, _, _ => false
  | "DC", [cutS, outS, inS, prefS, startS, endS] =>
    match cutS.toNat?, outS.toNat?, inS.toNat?, prefS.toNat?, startS.toNat?, endS.toNat? with
    | some cut, some outer, some inner, some prefN, some startI, some endJ =>
      DC.verifyDC t cut outer inner prefN startI endJ
    | _, _, _, _, _, _ => false
  | _, _ => false

theorem verifyWordMachine_sound {mode : String} {t : Term} {params : List String}
    (h : verifyWordMachine mode t params = true) : ¬ HasNormalForm t := by
  unfold verifyWordMachine at h
  split at h
  · split at h
    · exact RB.verifyRB_sound h
    · cases h
  · split at h
    · exact FC.verifyFC_sound h
    · cases h
  · split at h
    · exact TL.verifyTL_sound h
    · cases h
  · split at h
    · exact RS.verifyRS_sound h
    · cases h
  · split at h
    · exact UP.verifyUP_sound h
    · cases h
  · split at h
    · exact DC.verifyDC_sound h
    · cases h
  · cases h

def verifyBlcWordMachine (mode : String) (bits : String) (params : List String) : Bool :=
  match parseBlc bits with
  | none => false
  | some t => verifyWordMachine mode t params

theorem verifyBlcWordMachine_sound {mode bits : String} {params : List String}
    (h : verifyBlcWordMachine mode bits params = true) :
    ∃ t, parseBlc bits = some t ∧ ¬ HasNormalForm t := by
  unfold verifyBlcWordMachine at h
  cases hp : parseBlc bits with
  | none => rw [hp] at h; cases h
  | some t => rw [hp] at h; exact ⟨t, rfl, verifyWordMachine_sound h⟩

def verifyBlcWordMachineLine (tokens : List String) : Bool :=
  match tokens with
  | "BWM" :: mode :: bits :: params => verifyBlcWordMachine mode bits params
  | _ => false

theorem verifyBlcWordMachineLine_sound {tokens : List String}
    (h : verifyBlcWordMachineLine tokens = true) :
    ∃ mode bits params t,
      tokens = "BWM" :: mode :: bits :: params ∧
      parseBlc bits = some t ∧ ¬ HasNormalForm t := by
  unfold verifyBlcWordMachineLine at h
  split at h
  · rename_i mode bits params
    obtain ⟨t, hp, hdiv⟩ := verifyBlcWordMachine_sound h
    exact ⟨mode, bits, params, t, rfl, hp, hdiv⟩
  · cases h

-- ============================================================================
-- Positive `#guard` checks: all 7 BLC 44 WordMachines targets (all 6 modes)
-- ============================================================================

-- Row 1 (RB — RigidBranch)
#guard verifyBlcWordMachineLine
  ["BWM", "RB", "00010001101000010110000101110001100111010110", "1", "1", "1", "0", "1", "1"] == true

-- Row 2 (UP — UnaryPump)
#guard verifyBlcWordMachineLine
  ["BWM", "UP", "01000101101010000001011000011100111000110110", "1", "2", "1",
   "PKPPKKKKKKKKKKKKKKKi", "PKPPKKKKKKKK", "R:?=i;?,PKKKKKKKK?=KKKKKKi"] == true

-- Row 3 (FC L — ForcingChain left; LID 358566945)
#guard verifyBlcWordMachineLine
  ["BWM", "FC", "01000101101010000110000001111001100111000110", "L", "1", "1", "2"] == true

-- Row 6 (TL — ThreeLayers)
#guard verifyBlcWordMachineLine
  ["BWM", "TL", "01000110011010000101100000000111110011101010", "1", "1", "3"] == true

-- Row 7 (DC — DemandCycle; LID 274586193)
#guard verifyBlcWordMachineLine
  ["BWM", "DC", "01000110011010000110000001111001100110001110", "1", "1", "2", "65", "6", "22"] == true

-- Row 8 (FC R — ForcingChain right; LID 358566993)
#guard verifyBlcWordMachineLine
  ["BWM", "FC", "01000110011010000110000001111001100111000110", "R", "1", "1", "2"] == true

-- Row 10 (RS — Restart)
#guard verifyBlcWordMachineLine
  ["BWM", "RS", "01000110100001011000011100000011110011101010", "1", "-", "1", "1"] == true

-- ============================================================================
-- Negative `#guard` checks: normalizers (`I` and `c2 c2`) must be rejected
-- ============================================================================

-- I = λ.0 ("0010")
#guard verifyBlcWordMachineLine ["BWM", "RB", "0010", "1", "1", "1", "0", "1", "1"] == false
#guard verifyBlcWordMachineLine ["BWM", "FC", "0010", "L", "1", "1", "2"] == false
#guard verifyBlcWordMachineLine ["BWM", "TL", "0010", "1", "1", "3"] == false
#guard verifyBlcWordMachineLine ["BWM", "RS", "0010", "1", "-", "1", "1"] == false
#guard verifyBlcWordMachineLine ["BWM", "UP", "0010", "1", "2", "1", "PKPPKKKKKKKKKKKKKKKi", "PKPPKKKKKKKK", "R:?=i;?,PKKKKKKKK?=KKKKKKi"] == false
#guard verifyBlcWordMachineLine ["BWM", "DC", "0010", "1", "1", "2", "65", "6", "22"] == false

-- c2 c2 = (λ.λ.1 (1 0)) (λ.λ.1 (1 0))
#guard verifyBlcWordMachineLine ["BWM", "FC", "010000011001101000000110011010", "R", "1", "1", "2"] == false
#guard verifyBlcWordMachineLine ["BWM", "DC", "010000011001101000000110011010", "1", "1", "2", "65", "6", "22"] == false

end Limb.Theory.WordMachines
