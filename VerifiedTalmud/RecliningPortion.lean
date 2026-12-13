import VerifiedTalmud.Catalog

namespace Talmud.RecliningPortion
open Catalog

/- SOURCE: Jerusalem Talmud Pesachim 10:1:4.
MODELING: For an ordinary participant apply Joshua ben Levi’s reclining requirement to one qualifying portion. The two questions left unanswered are excluded. -/

def posture (p : Person) (reclined : Nat) (olive : Nat) := p=«rabbi-yehoshua-b-levi» ∧ olive≤reclined

theorem quantityAlone (reclined : Nat) (upright : Nat) (olive : Nat) : ¬posture «rabbi-yehoshua-b-levi» reclined olive → (olive≤reclined+upright ↔ olive-reclined≤upright) := by
  unfold posture at *
  grind

theorem finalUnit (reclined : Nat) (olive : Nat) : ¬posture «rabbi-yehoshua-b-levi» reclined olive ∧ posture «rabbi-yehoshua-b-levi» (reclined+1) olive ↔ reclined+1=olive := by
  unfold posture at *
  grind

end Talmud.RecliningPortion
