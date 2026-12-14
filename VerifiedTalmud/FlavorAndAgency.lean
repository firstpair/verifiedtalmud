import VerifiedTalmud.Catalog

namespace Talmud.FlavorAndAgency
open Catalog
set_option autoImplicit false

def grounds (d t : Prop) := (d ∨ t)

theorem separating (d t : Prop) : (grounds d t ∧ ¬(d ∧ t)) ↔ ¬(d ↔ t) := by
  unfold grounds at *
  grind

theorem removal (d t : Prop) : (grounds d False ∧ grounds False t) ↔ d ∧ t := by
  unfold grounds at *
  grind

end Talmud.FlavorAndAgency
