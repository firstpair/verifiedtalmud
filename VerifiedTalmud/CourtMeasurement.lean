import VerifiedTalmud.Catalog

namespace Talmud.CourtMeasurement
open Catalog
set_option autoImplicit false

def eligible (g c b : Prop) := (g ∧ c ∧ ¬b)

theorem court (g b : Prop) : (eligible g True b ∧ ¬eligible g False b) ↔ g ∧ ¬b := by
  unfold eligible at *
  grind

theorem limit (g c b : Prop) : (¬eligible g c b ∧ c) ↔ c ∧ (¬g ∨ b) := by
  unfold eligible at *
  grind

end Talmud.CourtMeasurement
