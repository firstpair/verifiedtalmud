import VerifiedTalmud.Catalog

namespace Talmud.PaternityEvidence
open Catalog

/- SOURCE: Jerusalem Talmud Ketubot 1:9:1.
MODELING: Test the specified claim. Model Gamliel’s reliance on her statement and Joshua’s demand for proof as sufficiency of the statement and necessity of proof respectively. -/

def believe (p : Person) (claim : Prop) (accepted : Prop) := p=«rabban-gamliel» ∧ (claim → accepted)

def require (p : Person) (proof : Prop) (accepted : Prop) := p=«rabbi-yehoshua-b-hananyah» ∧ (accepted → proof)

theorem necessaryEvidence (claim : Prop) (proof : Prop) (accepted : Prop) : believe «rabban-gamliel» claim accepted → require «rabbi-yehoshua-b-hananyah» proof accepted → claim → proof := by
  unfold believe require at *
  grind

theorem decisionSplit (claim : Prop) (proof : Prop) (accepted : Prop) : claim → ¬proof → (believe «rabban-gamliel» claim accepted ↔ ¬require «rabbi-yehoshua-b-hananyah» proof accepted) := by
  unfold believe require at *
  grind

end Talmud.PaternityEvidence
