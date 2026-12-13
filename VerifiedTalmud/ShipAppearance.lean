import VerifiedTalmud.Catalog

namespace Talmud.ShipAppearance
open Catalog

/- SOURCE: Jerusalem Talmud Challah 4:5:3.
MODELING: Compare proposed offshore placement with Jonah’s explanation that drinking aboard a ship removes the concern even inside. -/

def outside (inside : Prop) := ¬inside

def defense (p : Person) (inside : Prop) (ship : Prop) := p=«rabbi-yonah» ∧ (¬inside ∨ ship)

theorem additionalDefense (inside : Prop) (ship : Prop) : defense «rabbi-yonah» inside ship ∧ ¬outside inside ↔ inside ∧ ship := by
  unfold outside defense at *
  grind

theorem locationInference (inside : Prop) (ship : Prop) : ¬ship → (defense «rabbi-yonah» inside ship ↔ outside inside) := by
  unfold outside defense at *
  grind

end Talmud.ShipAppearance
