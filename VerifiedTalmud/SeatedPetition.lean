import VerifiedTalmud.Catalog

namespace Talmud.SeatedPetition
open Catalog
set_option autoImplicit false

def hearing (p : Person) (r s : Prop) := p=«rav-nachman-b-yaakov» ∧ (r ∨ s)

theorem posture (r : Prop) : (hearing «rav-nachman-b-yaakov» r False ∧ hearing «rav-nachman-b-yaakov» r True) ↔ r := by
  unfold hearing at *
  grind

theorem underdetermined (s : Prop) : (hearing «rav-nachman-b-yaakov» True s ∧ hearing «rav-nachman-b-yaakov» False s) ↔ s := by
  unfold hearing at *
  grind

end Talmud.SeatedPetition
