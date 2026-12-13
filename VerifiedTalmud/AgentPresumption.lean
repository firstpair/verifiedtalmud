import VerifiedTalmud.Catalog

namespace Talmud.AgentPresumption
open Catalog

/- SOURCE: Chullin 12a:8–10.
MODELING: Contrast Dimi’s uniform presumption challenge with Nahman’s independent expertise ground and the authorization problem. Model sufficiency of the agent presumption for either outcome. -/

def first (p : Person) (agent : Prop) (expert : Prop) := p=«rav-nachman-b-yaakov» ∧ (agent ∨ expert)

def second (agent : Prop) (authorization : Prop) := agent ∨ authorization

theorem differentAnswers (agent : Prop) (expert : Prop) (authorization : Prop) : first «rav-nachman-b-yaakov» agent expert ∧ ¬second agent authorization ↔ expert ∧ ¬agent ∧ ¬authorization := by
  unfold first second at *
  grind

theorem uniformResult (agent : Prop) (expert : Prop) (authorization : Prop) : ¬agent → ((first «rav-nachman-b-yaakov» agent expert ↔ second agent authorization) ↔ (expert ↔ authorization)) := by
  unfold first second at *
  grind

end Talmud.AgentPresumption
