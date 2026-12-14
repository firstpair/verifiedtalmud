import VerifiedTalmud.Catalog

namespace Talmud.FodderExplanation
open Catalog

/- SOURCE: Jerusalem Talmud Challah 4:4:19.
MODELING: Compare Jonah's consistency account for Akiva with Yose's separate ground concerning animal feed. Treat each as sufficient within the proposed explanation only. -/

def jonahRule (p : Person) (unchanged : Prop) (outcome : Prop) := p=«rabbi-yonah» ∧ (unchanged → outcome)

def alternative (unusual : Prop) (outcome : Prop) := unusual → outcome

theorem inferenceBlocked (unusual : Prop) (outcome : Prop) : unusual → outcome → alternative unusual outcome ∧ ∀ b : Prop, jonahRule «rabbi-yonah» b outcome := by
  unfold jonahRule alternative at *
  grind

theorem disconfirmingEvidence (unchanged : Prop) (unusual : Prop) (outcome : Prop) : jonahRule «rabbi-yonah» unchanged outcome → alternative unusual outcome → ¬outcome → ¬unchanged ∧ ¬unusual := by
  unfold jonahRule alternative at *
  grind

end Talmud.FodderExplanation
