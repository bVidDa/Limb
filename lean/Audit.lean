import Verify
import Links
import Routes

def main (args : List String) : IO Unit :=
  match args with
  | "links" :: rest => Limb.Links.linksMain rest
  | "routes" :: rest => Limb.Routes.routesMain rest
  | "certs" :: rest => verifyMain rest
  | _ => verifyMain args
