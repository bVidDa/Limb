import Verify
import Links
import Routes
import BlcVerifyExt
import BlcVerify
import BlcParallel
import Theory.Schemes
import Theory.Memory
import Theory.Patterns
import Theory.Rates
import Theory.Intersections
import Theory.Unitaries
import Theory.IndSchemes
import Theory.CounterMarks
import Theory.IndexedMarks
import Theory.Towers2
import Theory.NonErasing
import Theory.Ctl
import Theory.Relay

def main (args : List String) : IO Unit :=
  match args with
  | "links" :: rest => Limb.Links.linksMain rest
  | "routes" :: rest => Limb.Routes.routesMain rest
  | "certs" :: rest => verifyMain rest
  | "blc" :: rest => Limb.BlcParallel.blcParallelMain rest
  | "schemes" :: [path, total] => do
    let some expected := total.toNat?
      | throw (IO.userError s!"Invalid expected count: {total}")
    Limb.Theory.Schemes.audit (← Limb.Verify.openStream path) expected
  | "schemes" :: _ =>
    throw (IO.userError "Usage: limb_verify schemes <file|-> <expected>")
  | "memory" :: [path] => do
    Limb.Theory.Memory.audit (← Limb.Verify.openStream path)
  | "memory" :: _ =>
    throw (IO.userError "Usage: limb_verify memory <file|->")
  | "patterns" :: [path, total] => do
    let some expected := total.toNat?
      | throw (IO.userError s!"Invalid expected count: {total}")
    Limb.Theory.Patterns.audit (← Limb.Verify.openStream path) expected
  | "patterns" :: _ =>
    throw (IO.userError "Usage: limb_verify patterns <file|-> <expected>")
  | "rates" :: [path, total] => do
    let some expected := total.toNat?
      | throw (IO.userError s!"Invalid expected count: {total}")
    Limb.Theory.Rates.audit (← Limb.Verify.openStream path) expected
  | "rates" :: _ =>
    throw (IO.userError "Usage: limb_verify rates <file|-> <expected>")
  | "intersections" :: [path, total] => do
    let some expected := total.toNat?
      | throw (IO.userError s!"Invalid expected count: {total}")
    Limb.Theory.Intersections.audit (← Limb.Verify.openStream path) expected
  | "intersections" :: _ =>
    throw (IO.userError "Usage: limb_verify intersections <file|-> <expected>")
  | "unitaries" :: [path, total] => do
    let some expected := total.toNat?
      | throw (IO.userError s!"Invalid expected count: {total}")
    Limb.Theory.Unitaries.audit (← Limb.Verify.openStream path) expected
  | "unitaries" :: _ =>
    throw (IO.userError "Usage: limb_verify unitaries <file|-> <expected>")
  | "indschemes" :: [path, total] => do
    let some expected := total.toNat?
      | throw (IO.userError s!"Invalid expected count: {total}")
    Limb.Theory.IndSchemes.audit (← Limb.Verify.openStream path) expected
  | "indschemes" :: _ =>
    throw (IO.userError "Usage: limb_verify indschemes <file|-> <expected>")
  | "countermarks" :: [path, total] => do
    let some expected := total.toNat?
      | throw (IO.userError s!"Invalid expected count: {total}")
    Limb.Theory.CounterMarks.audit (← Limb.Verify.openStream path) expected
  | "countermarks" :: _ =>
    throw (IO.userError "Usage: limb_verify countermarks <file|-> <expected>")
  | "indexedmarks" :: [path, total] => do
    let some expected := total.toNat?
      | throw (IO.userError s!"Invalid expected count: {total}")
    Limb.Theory.IndexedMarks.audit (← Limb.Verify.openStream path) expected
  | "indexedmarks" :: _ =>
    throw (IO.userError "Usage: limb_verify indexedmarks <file|-> <expected>")
  | "towers2" :: [path, total] => do
    let some expected := total.toNat?
      | throw (IO.userError s!"Invalid expected count: {total}")
    Limb.Theory.Towers2.audit (← Limb.Verify.openStream path) expected
  | "towers2" :: _ =>
    throw (IO.userError "Usage: limb_verify towers2 <file|-> <expected>")
  | "lambdai" :: [path, total] => do
    let some expected := total.toNat?
      | throw (IO.userError s!"Invalid expected count: {total}")
    Limb.Theory.NonErasing.audit (← Limb.Verify.openStream path) expected
  | "lambdai" :: _ =>
    throw (IO.userError "Usage: limb_verify lambdai <file|-> <expected>")
  | "ctl" :: [path, total] => do
    let some expected := total.toNat?
      | throw (IO.userError s!"Invalid expected count: {total}")
    Limb.Theory.Ctl.audit (← Limb.Verify.openStream path) expected
  | "ctl" :: _ =>
    throw (IO.userError "Usage: limb_verify ctl <file|-> <expected>")
  | "relay" :: [path, total] => do
    let some expected := total.toNat?
      | throw (IO.userError s!"Invalid expected count: {total}")
    Limb.Theory.Relay.audit (← Limb.Verify.openStream path) expected
  | "relay" :: _ =>
    throw (IO.userError "Usage: limb_verify relay <file|-> <expected>")
  | _ => verifyMain args
