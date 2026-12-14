import VerifiedTalmud.Catalog

namespace Talmud.WitnessedResidence
open Catalog
set_option autoImplicit false

def allowed (o w b : Prop) := (o ∨ w ∧ b)

theorem objection (o b : Prop) (h : ¬o) : (¬allowed o False b ∧ allowed o True b) ↔ b := by
  unfold allowed at *
  grind

theorem ordinary (o b : Prop) : (allowed o True b ∧ allowed o False b) ↔ o := by
  unfold allowed at *
  grind

end Talmud.WitnessedResidence
