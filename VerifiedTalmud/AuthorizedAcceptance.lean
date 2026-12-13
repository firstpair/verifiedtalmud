import VerifiedTalmud.Catalog

namespace Talmud.AuthorizedAcceptance
open Catalog

/- SOURCE: Kiddushin 19a:13.
MODELING: Nahman’s specific authorization case as reported by Rava, without assuming general agency competence or a converse. -/

def route (p : Person) (authorized : Prop) (accepts : Prop) (effect : Prop) := p=«rav-nachman-b-yaakov» ∧ (authorized ∧ accepts → effect)

theorem failureCondition (authorized : Prop) (accepts : Prop) (effect : Prop) : route «rav-nachman-b-yaakov» authorized accepts effect → authorized → ¬effect → ¬accepts := by
  unfold route at *
  grind

theorem authorizationMatters (authorized : Prop) (accepts : Prop) (effect : Prop) : route «rav-nachman-b-yaakov» authorized accepts effect ∧ ¬(accepts → effect) ↔ ¬authorized ∧ accepts ∧ ¬effect := by
  unfold route at *
  grind

end Talmud.AuthorizedAcceptance
