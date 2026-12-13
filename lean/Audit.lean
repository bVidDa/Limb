import Verify
import Links
import Routes
import Theory.Schemes
import Theory.Memory

def main (args : List String) : IO Unit :=
  match args with
  | "links" :: rest => Limb.Links.linksMain rest
  | "routes" :: rest => Limb.Routes.routesMain rest
  | "certs" :: rest => verifyMain rest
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
  | _ => verifyMain args
