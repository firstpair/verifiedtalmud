import VerifiedTalmud.Catalog

namespace Talmud.GourdBallast
open Catalog

/- SOURCE: Jerusalem Talmud Shabbat 17:6:1–2.
MODELING: Test the objection to Yohanan. A stone fixed into the vessel is treated as part of it. Restrict the loose stone discussion to the basket reading requiring food. Exclude ballast and infant cases. -/

def accounted (p : Person) (fixed : Prop) (food : Prop) := p=«rabbi-yochanan-b-napacha» ∧ (fixed ∨ food)

theorem criterion (fixed : Prop) (food : Prop) (h : ¬food) : accounted «rabbi-yochanan-b-napacha» fixed food ↔ fixed := by
  unfold accounted at *
  grind

theorem consequence (fixed : Prop) (food : Prop) : accounted «rabbi-yochanan-b-napacha» fixed True ∧ ¬accounted «rabbi-yochanan-b-napacha» fixed food ↔ ¬fixed ∧ ¬food := by
  unfold accounted at *
  grind

end Talmud.GourdBallast
