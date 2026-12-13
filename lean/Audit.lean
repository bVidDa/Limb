import Verify
import Links
import Routes
import BlcVerify
import Theory.Schemes
import Theory.Memory
import Theory.Patterns
import Theory.Rates

def main (args : List String) : IO Unit :=
  match args with
  | "links" :: rest => Limb.Links.linksMain rest
  | "routes" :: rest => Limb.Routes.routesMain rest
  | "certs" :: rest => verifyMain rest
  | "blc" :: rest => blcMain rest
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
  | _ => verifyMain args
