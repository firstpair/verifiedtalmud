import VerifiedTalmud.Catalog

namespace Talmud.CourtPermission
open Catalog
set_option autoImplicit false

def exempt (court married : Prop) := court ∧ married

theorem outside (c m : Prop) : (c ∧ ¬exempt c m) ↔ c ∧ ¬m := by
  unfold exempt at *
  grind

theorem insufficient (a b : Prop) : (exempt True a ↔ exempt False b) ↔ ¬a := by
  unfold exempt at *
  grind

end Talmud.CourtPermission
