<#
.SYNOPSIS
Full 100% Lean 4 audit across all 81 modules (16 root kernel + 65 Theory) and all theorems.

.DESCRIPTION
1. Static scan rejecting sorry/axiom/unsafe/implemented_by/ofReduceBool/trustCompiler/native_decide/partial
   outside `--` line comments and nested `/- ... -/` block comments across all 81 `.lean` files.
2. Strict zero-warning parallel DAG compilation of all 81 `.lean` files in exact dependency order.
3. Single `lean --stdin -R lean` `#print axioms` session verifying all kernel and Theory theorems
   depend only on standard Lean axioms.
#>
param(
    [int]$Jobs = 0
)
$ErrorActionPreference = "Stop"
if ($Jobs -le 0) {
    $Jobs = [Math]::Max(1, [Math]::Min([Environment]::ProcessorCount, 8))
}

$Root = Split-Path -Parent $PSScriptRoot
$IsWin = ($env:OS -eq "Windows_NT") -or ($PSVersionTable.Platform -eq "Win32NT")
$LeanExeName = if ($IsWin) { "lean.exe" } else { "lean" }
$LeanBin = Join-Path (& lean --print-prefix).Trim() "bin"
$lean = Join-Path $LeanBin $LeanExeName
$OutDir = Join-Path (Join-Path $Root "target") "lean"
New-Item -ItemType Directory -Force -Path (Join-Path $OutDir "Theory") | Out-Null

$RootBaseModules = @("Trap", "Confluence", "OmegaCore", "OmegaNormVerify", "OmegaDivVerify", "OmegaVerify", "Verify", "Omega", "Links", "Recurrence", "Height", "Routes")
$TheoryModules = @(
    "Common", "Tape", "Church", "Towers", "Iterators", "SelfIter", "Inversion",
    "Families", "Closures", "Passive", "Traces", "Demand", "Separation",
    "Schemes", "Memory", "Patterns", "Rates", "Intersections", "Unitaries",
    "IndSchemes", "CounterMarks", "IndexedMarks", "Towers2",
    "SimpleTypes", "DecoratedChurch", "LambdaI", "NonErasing", "Ctl", "Relay",
    "IsolatedPump", "TauMarks", "HoleReturn",
    "WordMachinesCore", "WordMachinesTL", "WordMachinesRS", "WordMachinesUP",
    "WordMachinesDCBase", "WordMachinesDCProbe", "WordMachinesDC", "WordMachines",
    "ExponentStack", "EndoClassesCore", "EndoClasses",
    "BohmLoopWeak", "BohmLoopMulti", "BohmLoop", "DemandNormCore", "DemandNorm",
    "PreTrap", "CounterLoopCore", "CounterLoop", "SystemF",
    "BetaLength", "NormalOrder", "EtaPostpone", "KrivineParam", "CounterLoopIndPeel",
    "DagNorm", "KrivineParamStepsCore", "KrivineParamSteps", "AppRepPeel",
    "KrivinePds", "KConveyor", "NonErasingPeel", "KAlgebraNorm"
)
$RootTailModules = @("BlcVerifyExt", "BlcVerify", "BlcParallel", "Audit")

$AllModules = @($RootBaseModules) + @($TheoryModules | ForEach-Object { "Theory/$_" }) + @($RootTailModules)

$RootTheorems = @(
    # Trap (3)
    "Limb.Trap.Marked.closed", "Limb.Trap.noNormalForm", "Limb.Trap.sound",
    # Confluence (5)
    "Limb.Trap.confluence", "Limb.Trap.backwards", "Limb.Trap.cofinal",
    "Limb.Trap.complete", "Limb.Trap.fixed",
    # Verify (7)
    "Limb.Verify.periodic", "Limb.Verify.verified", "Limb.Verify.irreducible",
    "Limb.Verify.normalVerified", "Limb.Verify.periodic735273",
    "Limb.Verify.Batch.accepts_eq", "Limb.Verify.Batch.verified",
    # Omega (5)
    "Limb.Omega.stable", "Limb.Omega.bad", "Limb.Omega.separation",
    "Limb.Omega.characterization", "Limb.Omega.reachable",
    # Links (7)
    "Limb.Links.Joined.symm", "Limb.Links.Joined.trans", "Limb.Links.Joined.transfer",
    "Limb.Links.Joined.normalizes", "Limb.Links.Arrival.negative",
    "Limb.Links.Arrival.classify", "Limb.Links.Arrival.distinct",
    # Recurrence (3)
    "Limb.Recurrence.project", "Limb.Recurrence.recurrence", "Limb.Recurrence.endless",
    # Height (3)
    "Limb.Height.standard", "Limb.Height.Stops.mono", "Limb.Height.project",
    # Routes (3)
    "Limb.Routes.projectSpine", "Limb.Routes.grows", "Limb.Routes.required",
    # OmegaVerify suite (OmegaCore + OmegaNormVerify + OmegaDivVerify + OmegaVerify)
    "Limb.OmegaVerify.subst_neutral_normal", "Limb.OmegaVerify.contraction_13_16",
    "Limb.OmegaVerify.postfix_le_mu", "Limb.OmegaVerify.trunc430_le_mu",
    "Limb.OmegaVerify.subst_erasing_neutral", "Limb.OmegaVerify.subst_I_preserve",
    "Limb.OmegaVerify.subst_K_erasing", "Limb.OmegaVerify.subst_1safe_preserve",
    "Limb.OmegaVerify.subst_Kcomb_preserve", "Limb.OmegaVerify.subst_KI_preserve",
    "Limb.OmegaVerify.app_normal_erasing_neutral", "Limb.OmegaVerify.specLAppKI_l3xy",
    "Limb.OmegaVerify.specLAppK_l3xy", "Limb.OmegaVerify.subst_Na_preserve",
    "Limb.OmegaVerify.specLApp1_lam_modeNa_closed", "Limb.OmegaVerify.specLApp1_erasing_lam_modeNa",
    "Limb.OmegaVerify.thrush_sound", "Limb.OmegaVerify.norm_sound",
    "Limb.OmegaVerify.rDiv_safe", "Limb.OmegaVerify.HasMark.app_li_v0",
    "Limb.OmegaVerify.HasMark.app_l3xy", "Limb.OmegaVerify.marked_delta_37",
    "Limb.OmegaVerify.marked_m38_left", "Limb.OmegaVerify.marked_m38_right",
    "Limb.OmegaVerify.hasMark_m40_r", "Limb.OmegaVerify.hasMark_m2_i",
    "Limb.OmegaVerify.hasMark_f55_self", "Limb.OmegaVerify.marked_m2_kself_left",
    "Limb.OmegaVerify.marked_m2_kself_right", "Limb.OmegaVerify.hasMark_m2u0_of_b2U0",
    "Limb.OmegaVerify.hasMark_m2t_of_b2Top", "Limb.OmegaVerify.hasMark_i17_app",
    "Limb.OmegaVerify.hasMark_delta_i17", "Limb.OmegaVerify.marked_f62",
    "Limb.OmegaVerify.marked_g60", "Limb.OmegaVerify.hasMark_g61_lam",
    "Limb.OmegaVerify.hasMark_g61_k", "Limb.OmegaVerify.hasMark_m3d_lam",
    "Limb.OmegaVerify.marked_m63_t1", "Limb.OmegaVerify.marked_m63_t2",
    "Limb.OmegaVerify.marked_m63_t3", "Limb.OmegaVerify.b2_2v_mark6",
    "Limb.OmegaVerify.hasMark_m2open_of_b2_2v", "Limb.OmegaVerify.hasMark_m44_of_b2_2v",
    "Limb.OmegaVerify.div_mark_sound", "Limb.OmegaVerify.dtop_divergent",
    "Limb.OmegaVerify.norm_div_disjoint", "Limb.OmegaVerify.kStepCheck_sound",
    "Limb.OmegaVerify.k_closed_certified", "Limb.OmegaVerify.omega_interval_certified",
    "Limb.OmegaVerify.omega_lower_gt_4119_32768", "Limb.OmegaVerify.omega_lower40_gt_2059_16384",
    "Limb.OmegaVerify.omega_lower41_gt_32959_262144", "Limb.OmegaVerify.omega_lower42_gt_515_4096",
    "Limb.OmegaVerify.omega_lower42_gt_65923_524288",
    # BlcVerify (24)
    "Limb.BlcVerify.blcVerified", "Limb.BlcVerify.verifyBlcTable_eq",
    "Limb.BlcVerify.blcTableVerified", "Limb.BlcVerify.blcNormalVerified",
    "Limb.BlcVerify.blcRouteVerified", "Limb.BlcVerify.blcPatternVerified",
    "Limb.BlcVerify.blcRateVerified", "Limb.BlcVerify.blcSchemeVerified",
    "Limb.BlcVerify.blcUnitaryVerified", "Limb.BlcVerify.blcNestedRateVerified",
    "Limb.BlcVerify.blcInterVerified", "Limb.BlcVerify.blcIndVerified",
    "Limb.BlcVerify.blcCounterVerified", "Limb.BlcVerify.blcIndexedVerified",
    "Limb.BlcVerify.blcTowers2Verified", "Limb.BlcVerify.sn_hasNormalForm",
    "Limb.BlcVerify.blcSimpleTypeVerified", "Limb.BlcVerify.blcEvenBlockVerified",
    "Limb.BlcVerify.blcLambdaIVerified", "Limb.BlcVerify.blcCtlVerified",
    "Limb.BlcVerify.blcRelayVerified", "Limb.BlcVerify.blcWrapVerified",
    "Limb.BlcVerify.blcLambdaIWrapVerified", "Limb.BlcVerify.blcLineDivergentVerified",
    # BlcVerifyExt (3)
    "Limb.BlcVerifyExt.verifyAtomDivV12_sound", "Limb.BlcVerifyExt.verifyNormV12_sound",
    "Limb.BlcVerifyExt.blcEtaVerified"
)

$TheoryTheorems = @(
    "Limb.Theory.Common.normal_I", "Limb.Theory.Tape.one",
    "Limb.Theory.Church.exp", "Limb.Theory.Church.lid2844105", "Limb.Theory.Church.lid2844153",
    "Limb.Theory.Church.lid3201873", "Limb.Theory.Church.lid3202017", "Limb.Theory.Church.lid8315577",
    "Limb.Theory.Towers.sound",
    "Limb.Theory.Iterators.sum", "Limb.Theory.Iterators.mul", "Limb.Theory.Iterators.pow",
    "Limb.Theory.Iterators.zero_ne_num", "Limb.Theory.Iterators.Arith.reduce",
    "Limb.Theory.Iterators.repeat_repeat", "Limb.Theory.Iterators.sum_repeated",
    "Limb.Theory.Iterators.mul_repeated", "Limb.Theory.Iterators.iterate",
    "Limb.Theory.Iterators.counts_B", "Limb.Theory.Iterators.iterate_unique",
    "Limb.Theory.Iterators.num_unique", "Limb.Theory.Iterators.iterate_ne_num",
    "Limb.Theory.Inversion.bodies_iff", "Limb.Theory.Inversion.lower_iff",
    "Limb.Theory.Inversion.survives", "Limb.Theory.Inversion.sources_iff",
    "Limb.Theory.Inversion.all_steps", "Limb.Theory.Inversion.encounter",
    "Limb.Theory.Inversion.normalGoal", "Limb.Theory.Inversion.minimum",
    "Limb.Theory.Inversion.minimum_five", "Limb.Theory.Inversion.Cursor.optimal",
    "Limb.Theory.Families.compose", "Limb.Theory.Families.steps",
    "Limb.Theory.Families.Entry.transfer", "Limb.Theory.Families.check",
    "Limb.Theory.Closures.sound",
    "Limb.Theory.Passive.lid50118297", "Limb.Theory.Passive.lid50149401",
    "Limb.Theory.Passive.lid51673497", "Limb.Theory.Passive.sizeA",
    "Limb.Theory.Passive.sizeB", "Limb.Theory.Passive.sizeC",
    "Limb.Theory.Traces.closed", "Limb.Theory.Traces.accept",
    "Limb.Theory.Demand.lid38700297",
    "Limb.Theory.Separation.cert", "Limb.Theory.Separation.disjoint",
    "Limb.Theory.Separation.excludes", "Limb.Theory.Separation.excludes_power256",
    "Limb.Theory.Schemes.composeSub", "Limb.Theory.Schemes.bySize",
    "Limb.Theory.Schemes.byHead", "Limb.Theory.Schemes.Decreases.endless",
    "Limb.Theory.Schemes.family", "Limb.Theory.Schemes.verified", "Limb.Theory.Schemes.checkLine",
    "Limb.Theory.Memory.headFamily", "Limb.Theory.Memory.loopHead",
    "Limb.Theory.Memory.Entry.bad", "Limb.Theory.Memory.check",
    "Limb.Theory.Patterns.verified", "Limb.Theory.Patterns.checkLine",
    "Limb.Theory.Rates.verified", "Limb.Theory.Rates.checkLine",
    "Limb.Theory.Intersections.verified", "Limb.Theory.Intersections.checkLine",
    "Limb.Theory.Unitaries.verifiedN", "Limb.Theory.Unitaries.verifiedU",
    "Limb.Theory.Unitaries.checkLine",
    "Limb.Theory.IndSchemes.verifyIndTerm", "Limb.Theory.IndSchemes.checkLine",
    "Limb.Theory.CounterMarks.gSafe", "Limb.Theory.CounterMarks.safe_Rel",
    "Limb.Theory.CounterMarks.verifyCounterTerm", "Limb.Theory.CounterMarks.checkLine",
    "Limb.Theory.SelfIter.apply_Fk", "Limb.Theory.SelfIter.Fk_repeated",
    "Limb.Theory.SelfIter.repeated_to_BF", "Limb.Theory.SelfIter.normal_lam_BF",
    "Limb.Theory.SelfIter.blcBits_lam_BF2", "Limb.Theory.SelfIter.n2_gt_tet2_33",
    "Limb.Theory.SelfIter.n16_gt_pent2_17", "Limb.Theory.SelfIter.lid623394225_certified",
    "Limb.Theory.SelfIter.lid623394177_certified",
    "Limb.Theory.IndexedMarks.noNormalFormB", "Limb.Theory.IndexedMarks.safeB_IRel",
    "Limb.Theory.IndexedMarks.preSafeB_IRel", "Limb.Theory.IndexedMarks.checkSymI_sound",
    "Limb.Theory.IndexedMarks.gSafeB2", "Limb.Theory.IndexedMarks.gPreSafeB2",
    "Limb.Theory.IndexedMarks.evalG2_sound", "Limb.Theory.IndexedMarks.verifyIndexedTerm",
    "Limb.Theory.IndexedMarks.checkLine", "Limb.Theory.IndexedMarks.verifyBlcIndexedLine",
    "Limb.Theory.Towers2.safeB_MD", "Limb.Theory.Towers2.preSafeB_MD",
    "Limb.Theory.Towers2.evalMD_sound", "Limb.Theory.Towers2.verifyM",
    "Limb.Theory.Towers2.fEnc_inj", "Limb.Theory.Towers2.safeB_F",
    "Limb.Theory.Towers2.preSafeB_F", "Limb.Theory.Towers2.evalF_sound",
    "Limb.Theory.Towers2.verifyF", "Limb.Theory.Towers2.cfEnc_inj",
    "Limb.Theory.Towers2.cfDrop_add", "Limb.Theory.Towers2.safeB_CF",
    "Limb.Theory.Towers2.preSafeB_CF", "Limb.Theory.Towers2.evalCF_sound",
    "Limb.Theory.Towers2.verifyC", "Limb.Theory.Towers2.verifyTowers2Term",
    "Limb.Theory.Towers2.checkLine", "Limb.Theory.Towers2.verifyBlcTowers2Line",
    "Limb.Theory.SimpleTypes.fundamental", "Limb.Theory.SimpleTypes.HasType.of_iterDev",
    "Limb.Theory.SimpleTypes.checkHomog_sound", "Limb.Theory.SimpleTypes.inferTy_sound",
    "Limb.Theory.SimpleTypes.verifySimpleTypeTerm_sound", "Limb.Theory.SimpleTypes.verifyBlcSimpleTypeLine_sound",
    "Limb.Theory.DecoratedChurch.DecNum.normal", "Limb.Theory.DecoratedChurch.DecNum.blcBits_le",
    "Limb.Theory.DecoratedChurch.Fpre_self_normal", "Limb.Theory.DecoratedChurch.delta_Fpre_normal",
    "Limb.Theory.DecoratedChurch.blcBits_lam_Upre2", "Limb.Theory.DecoratedChurch.delta_Jpost_normal",
    "Limb.Theory.DecoratedChurch.bb43_winner_gt_hex2_4", "Limb.Theory.DecoratedChurch.bb43_winner_beats_runner_up",
    "Limb.Theory.DecoratedChurch.cls_NN", "Limb.Theory.DecoratedChurch.cls_NA",
    "Limb.Theory.DecoratedChurch.cls_NP", "Limb.Theory.DecoratedChurch.cls_Const",
    "Limb.Theory.DecoratedChurch.cls_R", "Limb.Theory.DecoratedChurch.cls_P_ind",
    "Limb.Theory.DecoratedChurch.cls_lam_sub_P", "Limb.Theory.DecoratedChurch.cls_norm_lam",
    "Limb.Theory.DecoratedChurch.verifyEvenBlockTerm_sound", "Limb.Theory.DecoratedChurch.verifyBlcEvenBlockLine_sound",
    "Limb.Theory.LambdaI.isLambdaI_lift", "Limb.Theory.LambdaI.isLambdaI_subst",
    "Limb.Theory.LambdaI.uses_beta_pos", "Limb.Theory.LambdaI.isLambdaI_beta",
    "Limb.Theory.LambdaI.isLambdaI_steps", "Limb.Theory.LambdaI.Plus.subst_arg",
    "Limb.Theory.LambdaI.sn_head_expand", "Limb.Theory.LambdaI.lambdaI_sn",
    "Limb.Theory.LambdaI.lambdaI_subterm_div", "Limb.Theory.LambdaI.lambdaI_subterm_wrap_div",
    "Limb.Theory.LambdaI.SN.no_chain", "Limb.Theory.LambdaI.lambdaI_no_chain",
    "Limb.Theory.NonErasing.verifySubRec", "Limb.Theory.NonErasing.verifySubScheme",
    "Limb.Theory.NonErasing.verifyActionChain", "Limb.Theory.NonErasing.verifyCompGrammar",
    "Limb.Theory.NonErasing.verifyTurnStack", "Limb.Theory.NonErasing.verifyLambdaITerm",
    "Limb.Theory.NonErasing.checkLine", "Limb.Theory.NonErasing.verifyBlcLambdaILine_sound",
    "Limb.Theory.Ctl.hasNormalForm_fullNorm", "Limb.Theory.Ctl.fullNorm_evalSpec",
    "Limb.Theory.Ctl.checkCtlTable_sound", "Limb.Theory.Ctl.verifyBlcCtlLine_sound",
    "Limb.Theory.Relay.safeB_Id", "Limb.Theory.Relay.preSafeB_Id",
    "Limb.Theory.Relay.evalIdR_sound", "Limb.Theory.Relay.safeB_D",
    "Limb.Theory.Relay.preSafeB_D", "Limb.Theory.Relay.evalDelayR_sound",
    "Limb.Theory.Relay.verifyBlcRelayLine_sound",
    "Limb.Theory.IsolatedPump.verifyIsoPump_sound", "Limb.Theory.IsolatedPump.verifyBlcIsoPump_sound",
    "Limb.Theory.TauMarks.mterm_sn", "Limb.Theory.TauMarks.mstep_local_confluence",
    "Limb.Theory.TauMarks.mterm_unique_nf", "Limb.Theory.TauMarks.HasMNF.dropOne_lt",
    "Limb.Theory.TauMarks.checkCompLoop_sound", "Limb.Theory.TauMarks.verifyTauComp_sound",
    "Limb.Theory.TauMarks.verifyBlcTauMarks_sound",
    "Limb.Theory.HoleReturn.coversVal_sound", "Limb.Theory.HoleReturn.verifyHoleReturnTerm",
    "Limb.Theory.HoleReturn.verifyBlcHoleReturn_sound", "Limb.Theory.HoleReturn.verifyBlcHoleReturnLine_sound",
    "Limb.Theory.WordMachines.RB.verifyRB_sound", "Limb.Theory.WordMachines.FC.verifyFC_sound",
    "Limb.Theory.WordMachines.TL.verifyTL_sound", "Limb.Theory.WordMachines.RS.verifyRS_sound",
    "Limb.Theory.WordMachines.UP.verifyUP_sound", "Limb.Theory.WordMachines.DC.verifyDC_sound",
    "Limb.Theory.WordMachines.verifyWordMachine_sound", "Limb.Theory.WordMachines.verifyBlcWordMachine_sound",
    "Limb.Theory.WordMachines.verifyBlcWordMachineLine_sound",
    "Limb.Theory.ExponentStack.runStack_sound", "Limb.Theory.ExponentStack.parseStack_sound",
    "Limb.Theory.ExponentStack.verifyExpStackTerm_sound", "Limb.Theory.ExponentStack.verifyBlcExpStack_sound",
    "Limb.Theory.ExponentStack.verifyBlcExpStackLine_sound",
    "Limb.Theory.EndoClasses.sink_collapse", "Limb.Theory.EndoClasses.sink_sub_arr",
    "Limb.Theory.EndoClasses.checkStep_sound", "Limb.Theory.EndoClasses.verifyEndoCert_sound",
    "Limb.Theory.EndoClasses.verifyBlcEndo_sound", "Limb.Theory.EndoClasses.verifyBlcEndoLine_sound",
    "Limb.Theory.BohmLoopWeak.verifyPairLoop_sound",
    "Limb.Theory.BohmLoopMulti.verifyMultiHolePairLoop_sound",
    "Limb.Theory.BohmLoop.GenIterF.verifyIterF_sound", "Limb.Theory.BohmLoop.GenIterF2.verifyIterF2_sound",
    "Limb.Theory.BohmLoop.GenRB1B.verifyRB1B_sound",
    "Limb.Theory.BohmLoop.verifyBohmLoopCert_sound", "Limb.Theory.BohmLoop.verifyBohmLoopTerm_sound",
    "Limb.Theory.BohmLoop.verifyBlcBohmLoop_sound", "Limb.Theory.BohmLoop.verifyBlcBohmLoopLine_sound",
    "Limb.Theory.DemandNorm.isSub_sound", "Limb.Theory.DemandNorm.checkInst_sound",
    "Limb.Theory.DemandNorm.checkAppChainAux_sound", "Limb.Theory.DemandNorm.extractHeadAppArgs_sound",
    "Limb.Theory.DemandNorm.checkStep_sound", "Limb.Theory.DemandNorm.checkSteps_sound",
    "Limb.Theory.DemandNorm.verifyDemandCert_sound", "Limb.Theory.DemandNorm.verifyBlcDemand_sound",
    "Limb.Theory.DemandNorm.verifyBlcDemandLine_sound",
    "Limb.Theory.PreTrap.verifyPreTrapTerm_sound",
    "Limb.Theory.PreTrap.verifyBlcPreTrap_sound", "Limb.Theory.PreTrap.verifyBlcPreTrapLine_sound",
    "Limb.Theory.CounterLoop.verifyCounterLoopCert_sound", "Limb.Theory.CounterLoop.verifyCounterLoopTerm_sound",
    "Limb.Theory.CounterLoop.verifyBlcCounterLoop_sound", "Limb.Theory.CounterLoop.verifyBlcCounterLoopLine_sound",
    "Limb.Theory.SystemF.verifyBlcSystemF_sound", "Limb.Theory.SystemF.verifyBlcSystemFLine_sound",
    "Limb.Theory.BetaLength.splitStrict", "Limb.Theory.BetaLength.spare",
    "Limb.Theory.BetaLength.markedGain", "Limb.Theory.BetaLength.chainGain",
    "Limb.Theory.NormalOrder.square", "Limb.Theory.NormalOrder.maximalStep",
    "Limb.Theory.NormalOrder.maximal",
    "Limb.Theory.EtaPostpone.parEta_hasNormalForm", "Limb.Theory.EtaPostpone.parEta_div",
    "Limb.Theory.EtaPostpone.verifyEtaPrefix_sound", "Limb.Theory.EtaPostpone.verifyEtaPrefix_div",
    "Limb.Theory.KrivineParam.checkParamCert_sound",
    "Limb.Theory.KrivineParam.verifyKrivineParamTerm_sound",
    "Limb.Theory.KrivineParam.verifyBlcKrivineParamLine_sound",
    "Limb.Theory.CounterLoop.IndPeel.verifyAux_sound",
    "Limb.Theory.CounterLoop.IndPeel.verifyKCancel_sound",
    "Limb.Theory.CounterLoop.IndPeel.verifyOrdId_sound",
    "Limb.Theory.CounterLoop.IndPeel.verifyIndPeelTerm_sound",
    "Limb.Theory.CounterLoop.IndPeel.verifyBlcIndPeelLine_sound",
    "Limb.Theory.DagNorm.verifyDagCert_sound",
    "Limb.Theory.DagNorm.verifyBlcDagNorm_sound",
    "Limb.Theory.DagNorm.verifyBlcDagNormWire_sound",
    "Limb.Theory.KrivineParamSteps.verifyStepsTerm_sound",
    "Limb.Theory.KrivineParamSteps.verifyBlcStepsLine_sound",
    "Limb.Theory.AppRepPeel.verifyBarTerm_sound",
    "Limb.Theory.AppRepPeel.verifyBlcBarLine_sound",
    "Limb.Theory.KrivinePds.checkPDS_sound",
    "Limb.Theory.KrivinePds.verifyKrivinePdsTerm_sound",
    "Limb.Theory.KrivinePds.verifyBlcKrivinePdsLine_sound",
    "Limb.Theory.KConveyor.verifyKConveyorTerm_sound",
    "Limb.Theory.KConveyor.verifyBlcKConveyorLine_sound",
    "Limb.Theory.NonErasingPeel.verifyNonErasingPeelTerm_sound",
    "Limb.Theory.NonErasingPeel.verifyBlcNonErasingPeelLine_sound",
    "Limb.Theory.KAlgebraNorm.verifyKAlgCert_sound",
    "Limb.Theory.KAlgebraNorm.verifyBlcKAlg_sound",
    "Limb.Theory.KAlgebraNorm.verifyBlcKAlgLine_sound"
)

$AuditTheorems = @($RootTheorems) + @($TheoryTheorems)
$AllowedAxioms = @("propext", "Classical.choice", "Quot.sound")
$ForbiddenRe = [regex]'\b(sorry|axiom|unsafe|implemented_by|ofReduceBool|trustCompiler|native_decide|partial)\b'

function Strip-LeanComments {
    param([string]$Text)
    $sb = New-Object System.Text.StringBuilder($Text.Length)
    $n = $Text.Length
    $i = 0
    $blockDepth = 0
    $inLine = $false
    $inString = $false
    while ($i -lt $n) {
        $c = $Text[$i]
        $next = if ($i + 1 -lt $n) { $Text[$i + 1] } else { [char]0 }
        if ($inLine) {
            if ($c -eq "`n") {
                $inLine = $false
                [void]$sb.Append($c)
            }
            $i++
        } elseif ($blockDepth -gt 0) {
            if ($c -eq '/' -and $next -eq '-') {
                $blockDepth++
                $i += 2
            } elseif ($c -eq '-' -and $next -eq '/') {
                $blockDepth--
                $i += 2
            } else {
                if ($c -eq "`n") { [void]$sb.Append($c) }
                $i++
            }
        } elseif ($inString) {
            [void]$sb.Append($c)
            if ($c -eq '\' -and $i + 1 -lt $n) {
                [void]$sb.Append($next)
                $i += 2
            } else {
                if ($c -eq '"') { $inString = $false }
                $i++
            }
        } else {
            if ($c -eq '-' -and $next -eq '-') {
                $inLine = $true
                $i += 2
            } elseif ($c -eq '/' -and $next -eq '-') {
                $blockDepth = 1
                $i += 2
            } elseif ($c -eq '"') {
                $inString = $true
                [void]$sb.Append($c)
                $i++
            } else {
                [void]$sb.Append($c)
                $i++
            }
        }
    }
    return $sb.ToString()
}

$prevPath = $env:PATH
$prevLeanPath = $env:LEAN_PATH
Push-Location $Root
try {
    $pathSep = [System.IO.Path]::PathSeparator
    $env:PATH = "$LeanBin$pathSep$env:PATH"
    $env:LEAN_PATH = $OutDir

    $leanDir = Join-Path $Root "lean"
    $discovered = @(Get-ChildItem -Path $leanDir -Recurse -Filter *.lean |
        ForEach-Object {
            ($_.FullName.Substring($leanDir.Length + 1) -replace '\.lean$', '') -replace '\\', '/'
        })
    if ($discovered.Count -ne $AllModules.Count) {
        throw "Lean file count drift: disk has $($discovered.Count) files, audit expects $($AllModules.Count)"
    }
    foreach ($d in $discovered) {
        if ($AllModules -notcontains $d) { throw "Unaudited Lean module on disk: lean/$d.lean" }
    }

    Write-Host "==> 1. Static forbidden-construct scan ($($AllModules.Count) Lean files)" -ForegroundColor Cyan
    foreach ($mod in $AllModules) {
        $modRel = $mod -replace '/', [System.IO.Path]::DirectorySeparatorChar
        $src = Join-Path $leanDir "$modRel.lean"
        $stripped = Strip-LeanComments ([System.IO.File]::ReadAllText($src))
        $lines = $stripped -split "`r?`n"
        for ($ln = 0; $ln -lt $lines.Length; $ln++) {
            $m = $ForbiddenRe.Match($lines[$ln])
            if ($m.Success) {
                throw "Forbidden construct '$($m.Value)' in lean/$mod.lean:$($ln + 1): $($lines[$ln].Trim())"
            }
        }
    }
    Write-Host "  [ok] 0 forbidden constructs across $($AllModules.Count)/$($AllModules.Count) files"

    Write-Host "==> 2. Strict zero-warning parallel DAG compilation ($($AllModules.Count) modules, jobs=$Jobs)" -ForegroundColor Cyan
    $totalSw = [System.Diagnostics.Stopwatch]::StartNew()
    $modSet = New-Object 'System.Collections.Generic.HashSet[string]'
    foreach ($m in $AllModules) { [void]$modSet.Add($m) }
    $rdeps = @{}
    $indeg = @{}
    foreach ($m in $AllModules) {
        $rdeps[$m] = New-Object 'System.Collections.Generic.List[string]'
        $indeg[$m] = 0
    }
    foreach ($m in $AllModules) {
        $mRel = $m -replace '/', [System.IO.Path]::DirectorySeparatorChar
        $mSrc = Join-Path $leanDir "$mRel.lean"
        foreach ($line in [System.IO.File]::ReadAllLines($mSrc)) {
            if ($line -match '^\s*import\s+([A-Za-z0-9_.]+)') {
                $imp = $Matches[1] -replace '\.', '/'
                if ($modSet.Contains($imp)) {
                    $rdeps[$imp].Add($m)
                    $indeg[$m]++
                }
            }
        }
    }
    # Priority = longest downstream chain so the critical path never waits behind leaves.
    $prio = @{}
    function Get-ChainHeight([string]$m) {
        if ($prio.ContainsKey($m)) { return $prio[$m] }
        $best = 0
        foreach ($nxt in $rdeps[$m]) {
            $h = 1 + (Get-ChainHeight $nxt)
            if ($h -gt $best) { $best = $h }
        }
        $prio[$m] = $best
        return $best
    }
    foreach ($m in $AllModules) { [void](Get-ChainHeight $m) }

    $ready = New-Object 'System.Collections.Generic.List[string]'
    foreach ($m in $AllModules) {
        if ($indeg[$m] -eq 0) { $ready.Add($m) }
    }
    $running = New-Object 'System.Collections.Generic.List[object]'
    $completed = 0
    try {
        while ($ready.Count -gt 0 -or $running.Count -gt 0) {
            while ($ready.Count -gt 0 -and $running.Count -lt $Jobs) {
                $bestIdx = 0
                $bestH = $prio[$ready[0]]
                for ($k = 1; $k -lt $ready.Count; $k++) {
                    $kh = $prio[$ready[$k]]
                    if ($kh -gt $bestH) { $bestH = $kh; $bestIdx = $k }
                }
                $mod = $ready[$bestIdx]
                $ready.RemoveAt($bestIdx)
                $modRel = $mod -replace '/', [System.IO.Path]::DirectorySeparatorChar
                $src = Join-Path $leanDir "$modRel.lean"
                $olean = Join-Path $OutDir "$modRel.olean"
                $psi = New-Object System.Diagnostics.ProcessStartInfo
                $psi.FileName = $lean
                $psi.Arguments = "-R lean -o `"$olean`" `"$src`""
                $psi.WorkingDirectory = $Root
                $psi.UseShellExecute = $false
                $psi.RedirectStandardOutput = $true
                $psi.RedirectStandardError = $true
                $psi.EnvironmentVariables["LEAN_PATH"] = $OutDir
                $sw = [System.Diagnostics.Stopwatch]::StartNew()
                $proc = [System.Diagnostics.Process]::Start($psi)
                $running.Add([PSCustomObject]@{
                    Mod = $mod
                    Proc = $proc
                    OutTask = $proc.StandardOutput.ReadToEndAsync()
                    ErrTask = $proc.StandardError.ReadToEndAsync()
                    Sw = $sw
                })
            }
            if ($running.Count -gt 0) {
                $anyDone = $false
                for ($r = $running.Count - 1; $r -ge 0; $r--) {
                    $job = $running[$r]
                    if ($job.Proc.HasExited) {
                        $anyDone = $true
                        $job.Proc.WaitForExit()
                        $job.Sw.Stop()
                        $stdout = $job.OutTask.GetAwaiter().GetResult()
                        $stderr = $job.ErrTask.GetAwaiter().GetResult()
                        $code = $job.Proc.ExitCode
                        $job.Proc.Dispose()
                        $running.RemoveAt($r)
                        $combined = @($stdout, $stderr) -join "`n"
                        if ($code -ne 0) {
                            throw "Lean compilation failed on lean/$($job.Mod).lean:`n$($combined.Trim())"
                        }
                        if ($combined.Trim().Length -gt 0) {
                            throw "Warnings/output on lean/$($job.Mod).lean:`n$($combined.Trim())"
                        }
                        Write-Host ("  [ok] {0,-22} ({1,4} ms)" -f ($job.Mod -replace '/', '.'), $job.Sw.ElapsedMilliseconds)
                        $completed++
                        foreach ($nxt in $rdeps[$job.Mod]) {
                            $indeg[$nxt]--
                            if ($indeg[$nxt] -eq 0) { $ready.Add($nxt) }
                        }
                    }
                }
                if (-not $anyDone) { [System.Threading.Thread]::Sleep(20) }
            }
        }
        if ($completed -ne $AllModules.Count) {
            throw "Lean DAG cycle or unresolved dependency: compiled $completed/$($AllModules.Count) modules"
        }
    } finally {
        foreach ($job in $running) {
            try { if (-not $job.Proc.HasExited) { $job.Proc.Kill() } } catch {}
            try { $job.Proc.Dispose() } catch {}
        }
    }
    $totalSw.Stop()

    Write-Host "==> 3. Single-session kernel axiom audit ($($AuditTheorems.Count) theorems)" -ForegroundColor Cyan
    $stdinLines = New-Object System.Collections.Generic.List[string]
    foreach ($mod in $AllModules) {
        $stdinLines.Add("import " + ($mod -replace '/', '.'))
    }
    foreach ($thm in $AuditTheorems) {
        $stdinLines.Add("#print axioms $thm")
    }
    $auditOut = (($stdinLines -join "`n") + "`n") | & $lean --stdin -R lean 2>&1
    if ($LASTEXITCODE -ne 0) {
        throw "Kernel axiom audit failed:`n$($auditOut -join "`n")"
    }

    $seen = New-Object 'System.Collections.Generic.HashSet[string]'
    # Lean wraps long `#print axioms` lines; re-join continuation lines before parsing.
    $joined = (($auditOut | ForEach-Object { $_.ToString() }) -join "`n") -replace ",\s*\r?\n\s*", ", "
    foreach ($text in ($joined -split "`r?`n")) {
        if ($text -match "sorryAx|ofReduceBool|trustCompiler") {
            throw "Disallowed axiom detected: $text"
        }
        if ($text -match "^'([^']+)' does not depend on any axioms$") {
            [void]$seen.Add($Matches[1])
        } elseif ($text -match "^'([^']+)' depends on axioms: \[([^\]]+)\]$") {
            [void]$seen.Add($Matches[1])
            foreach ($ax in ($Matches[2] -split ",\s*")) {
                if ($AllowedAxioms -notcontains $ax) {
                    throw "Non-standard axiom '$ax' in: $text"
                }
            }
        } elseif ($text.Trim().Length -gt 0) {
            throw "Unexpected axiom audit output: $text"
        }
    }
    foreach ($thm in $AuditTheorems) {
        if (-not $seen.Contains($thm)) { throw "Missing theorem in axiom audit output: $thm" }
    }
    if ($seen.Count -ne $AuditTheorems.Count) {
        throw "Expected $($AuditTheorems.Count) audited theorems, saw $($seen.Count)"
    }

    Write-Host ("LEAN FULL AUDIT PASSED: {0}/{0} modules ({1} ms), {2}/{2} theorems ({3} root + {4} theory), 0 warnings, standard axioms only." -f $AllModules.Count, $totalSw.ElapsedMilliseconds, $seen.Count, $RootTheorems.Count, $TheoryTheorems.Count) -ForegroundColor Green
} finally {
    Pop-Location
    $env:PATH = $prevPath
    $env:LEAN_PATH = $prevLeanPath
}
