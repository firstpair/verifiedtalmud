import VerifiedTalmud.Catalog

namespace Talmud.CovenantLabels
open Catalog
set_option autoImplicit false

def labels (i c a : Prop) := ((c ↔ ¬i) ∧ (a ↔ i))

theorem misclassification (i c a : Prop) (x : labels i c a) : (a ↔ ¬c) ∧ ¬(a ↔ c) := by
  unfold labels at *
  grind

theorem reciprocal (i c a : Prop) (x : labels i c a) : labels (¬i) (¬c) (¬a) ∧ (¬a ↔ c) := by
  unfold labels at *
  grind

end Talmud.CovenantLabels
