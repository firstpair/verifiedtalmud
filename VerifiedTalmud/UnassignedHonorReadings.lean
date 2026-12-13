import VerifiedTalmud.Catalog

namespace Talmud.UnassignedHonorReadings
open Catalog

/- SOURCE: Sanhedrin 103b:3.
MODELING: Represent the two possible assignments of the honor arguments without deciding between them. Each scholar receives one reading and both readings occur. -/

def reports (y e : Person) (yDavid yNehemiah eDavid eNehemiah : Prop) := y=«rabbi-yochanan-b-napacha» ∧ e=«rabbi-elazar-b-pedat» ∧ ¬(yDavid ↔ yNehemiah) ∧ ¬(eDavid ↔ eNehemiah) ∧ (yDavid ∨ eDavid) ∧ (yNehemiah ∨ eNehemiah)

theorem reconstructingTheOther (yDavid : Prop) (yNehemiah : Prop) (eDavid : Prop) (eNehemiah : Prop) : reports «rabbi-yochanan-b-napacha» «rabbi-elazar-b-pedat» yDavid yNehemiah eDavid eNehemiah → (eDavid ↔ yNehemiah) ∧ (eNehemiah ↔ yDavid) := by
  unfold reports at *
  grind

theorem failureOfIdentification  : reports «rabbi-yochanan-b-napacha» «rabbi-elazar-b-pedat» True False False True ∧ reports «rabbi-yochanan-b-napacha» «rabbi-elazar-b-pedat» False True True False := by
  unfold reports at *
  grind

end Talmud.UnassignedHonorReadings
