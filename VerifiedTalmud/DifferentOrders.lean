import VerifiedTalmud.Catalog

namespace Talmud.DifferentOrders
open Catalog

/- SOURCE: Jerusalem Talmud Sotah 1:7:5.
MODELING: For Rabbi Mana's explanation distinguish order of performance from order in the stipulation. A true order bit denotes belly first. Compare the later proposal of corresponding order to wrongdoing as an additional hypothesis. -/

def contrast (actual : Prop) (warning : Prop) := ¬(actual ↔ warning)

def corresponds (actual : Prop) (uniform : Prop) (thighFirst : Prop) := uniform → (actual ↔ ¬thighFirst)

theorem oppositeWarning (actual : Prop) (warning : Prop) (uniform : Prop) (thighFirst : Prop) : contrast actual warning → corresponds actual uniform thighFirst → uniform → thighFirst → warning ∧ ¬actual := by
  unfold contrast corresponds at *
  grind

theorem inferringTheInitialOrder (actual : Prop) (warning : Prop) (uniform : Prop) (thighFirst : Prop) : corresponds actual uniform thighFirst → uniform → (actual ↔ warning) → ¬(warning ↔ thighFirst) := by
  unfold corresponds at *
  grind

end Talmud.DifferentOrders
