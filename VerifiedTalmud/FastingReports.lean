import VerifiedTalmud.Catalog

namespace Talmud.FastingReports
open Catalog

/- SOURCE: Jerusalem Talmud Yoma 8:4:3.
MODELING: Model the textual classification of the three listed disagreements only. Unknown judgment belongs to the physician. This is a textual exercise. -/

def classified (reporter p : Person) (patient doctor unsure : Prop) :=
 reporter=«rabbi-abahu» ∧ p=«rabbi-yochanan-b-napacha» ∧ ((patient ∧ ¬doctor ∧ ¬unsure) ∨ (¬patient ∧ doctor ∧ ¬unsure) ∨ (patient ∧ unsure))

theorem certain (a b : Prop) : classified «rabbi-abahu» «rabbi-yochanan-b-napacha» a b False ↔ (a ↔ ¬b) := by
  unfold classified at *
  grind

theorem additional (a : Prop) : classified «rabbi-abahu» «rabbi-yochanan-b-napacha» a False True ∧ ¬classified «rabbi-abahu» «rabbi-yochanan-b-napacha» a True False ↔ a := by
  unfold classified at *
  grind

end Talmud.FastingReports
