import VerifiedTalmud.Catalog

namespace Talmud.CookingStages
open Catalog

/- SOURCE: Avodah Zarah 38b:3.
MODELING: In the two-stage illustration mark Jewish participation positively, with the other participant performing every unmarked stage. Leave the alternative transmitter unresolved. -/

def permitted (p : Person) (placed : Prop) (turned : Prop) := p=«rabbi-yochanan-b-napacha» ∧ (placed ∨ turned)

theorem stageSymmetry (placed : Prop) (turned : Prop) : permitted «rabbi-yochanan-b-napacha» placed turned ↔ permitted «rabbi-yochanan-b-napacha» turned placed := by
  unfold permitted at *
  grind

theorem decisiveParticipation (turned : Prop) : permitted «rabbi-yochanan-b-napacha» True turned ∧ ¬permitted «rabbi-yochanan-b-napacha» False turned ↔ ¬turned := by
  unfold permitted at *
  grind

end Talmud.CookingStages
