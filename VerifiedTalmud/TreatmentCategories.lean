import VerifiedTalmud.Catalog

namespace Talmud.TreatmentCategories
open Catalog
set_option autoImplicit false

def comparison (p : Person) (d a n b : Prop) := p=«rav-yehudah-b-yechezkel» ∧ ((n ↔ ¬d) ∧ (b ↔ a))

theorem counter (d a n b : Prop) (h : comparison «rav-yehudah-b-yechezkel» d a n b) (k : ¬a) (l : ¬d) : n ∧ ¬b := by
  unfold comparison at *
  grind

theorem agreement (d a n b : Prop) (h : comparison «rav-yehudah-b-yechezkel» d a n b) : ((n ↔ b) ↔ (d ↔ ¬a)) := by
  unfold comparison at *
  grind

end Talmud.TreatmentCategories
