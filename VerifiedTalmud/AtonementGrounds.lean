import VerifiedTalmud.Catalog

namespace Talmud.AtonementGrounds
open Catalog

/- SOURCE: Jerusalem Talmud Shevuot 1:4:4.
MODELING: Mana’s joint list and Bun’s shared impurity are alternative sufficient reasons for treating the group as one. No identity claim for either name. -/

def supported (listed : Prop) (shared : Prop) := listed ∨ shared

theorem twoGrounds (listed : Prop) (shared : Prop) : listed ∧ shared → supported False shared ∧ supported listed False := by
  unfold supported at *
  grind

theorem genuineDependence (shared : Prop) : (supported True shared ∧ ¬supported False shared) ↔ ¬shared := by
  unfold supported at *
  grind

end Talmud.AtonementGrounds
