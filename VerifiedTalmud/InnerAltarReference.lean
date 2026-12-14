import VerifiedTalmud.Catalog

namespace Talmud.InnerAltarReference
open Catalog

/- SOURCE: Jerusalem Talmud Yoma 5:4:6.
MODELING: Nehemiah’s interpretation selects the inner altar and a position inside it. Compare the proposed analogy to the exterior position of the earlier offering. -/

def reading (p : Person) (innerAltar : Prop) (inside : Prop) := p=«rabbi-nehemiyah» ∧ innerAltar ∧ inside

def transfer (inside : Prop) (priorCase : Prop) := inside ↔ priorCase

theorem blockingAnalogy (innerAltar : Prop) (inside : Prop) (priorCase : Prop) : ¬priorCase → reading «rabbi-nehemiyah» innerAltar inside → ¬transfer inside priorCase := by
  unfold reading transfer at *
  grind

theorem distinctQuestions (innerAltar : Prop) (inside : Prop) (priorCase : Prop) : inside → ¬priorCase → ¬transfer inside priorCase ∧ (reading «rabbi-nehemiyah» innerAltar inside ↔ innerAltar) := by
  unfold reading transfer at *
  grind

end Talmud.InnerAltarReference
