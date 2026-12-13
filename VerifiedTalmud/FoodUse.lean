import VerifiedTalmud.Catalog

namespace Talmud.FoodUse
open Catalog

/- SOURCE: Jerusalem Talmud Megillah 1:7:1–2.
MODELING: Use Lakish’s food benefit reading. Compare preparation and serving among the enumerated utensils only, excluding unresolved harvesting cases. -/

def restricted (p : Person) (general prepares : Prop) := p=«rabbi-shimon-b-lakish» ∧ (general ∨ prepares)

theorem gap (a : Prop) : restricted «rabbi-shimon-b-lakish» True a ∧ ¬restricted «rabbi-shimon-b-lakish» False a ↔ ¬a := by
  unfold restricted at *
  grind

theorem pair (a b : Prop) : ¬(restricted «rabbi-shimon-b-lakish» False a ∨ restricted «rabbi-shimon-b-lakish» False b) ↔ ¬a ∧ ¬b := by
  unfold restricted at *
  grind

end Talmud.FoodUse
