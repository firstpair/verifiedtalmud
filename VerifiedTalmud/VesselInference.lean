import VerifiedTalmud.Catalog

namespace Talmud.VesselInference
open Catalog

/- SOURCE: Jerusalem Talmud Niddah 3:4:7.
MODELING: Model Johanan’s comparison as transferring the negative impurity conclusion without denying the maternal birth period. Parallel marks acceptance of the comparison. -/

def status (p : Person) (birth : Prop) := p=«shimon-bar-yochai» ∧ birth

def argument (p : Person) (carryImpure : Prop) (vesselImpure : Prop) (parallel : Prop) := p=«rabbi-yochanan-b-napacha» ∧ (parallel ∧ ¬carryImpure → ¬vesselImpure)

theorem separateConsequences (birth : Prop) (carryImpure : Prop) (vesselImpure : Prop) (parallel : Prop) : status «shimon-bar-yochai» birth → argument «rabbi-yochanan-b-napacha» carryImpure vesselImpure parallel → parallel → ¬carryImpure → birth ∧ ¬vesselImpure := by
  unfold status argument at *
  grind

theorem objectionCost (carryImpure : Prop) (vesselImpure : Prop) (parallel : Prop) : argument «rabbi-yochanan-b-napacha» carryImpure vesselImpure parallel → vesselImpure → ¬carryImpure → ¬parallel := by
  unfold argument at *
  grind

end Talmud.VesselInference
