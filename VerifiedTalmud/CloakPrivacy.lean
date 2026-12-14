import VerifiedTalmud.Catalog

namespace Talmud.CloakPrivacy
open Catalog

/- SOURCE: Eruvin 94a:4–5.
MODELING: Compare two possible motives for Shmuel’s hanging the cloak. Screen represents the action and requirement a legal need for it. Assume these two exhaust its proposed explanations. -/

def grounds (p : Person) (screen : Prop) (requirement : Prop) (privacy : Prop) := p=«shmuel-(amora)» ∧ (screen → requirement ∨ privacy)

theorem mistakenInference (screen : Prop) (requirement : Prop) (privacy : Prop) : grounds «shmuel-(amora)» screen requirement privacy → screen → ¬requirement → privacy := by
  unfold grounds at *
  grind

theorem compatibleMotives  : grounds «shmuel-(amora)» True False True ∧ grounds «shmuel-(amora)» True True False ∧ ¬grounds «shmuel-(amora)» True False False := by
  unfold grounds at *
  grind

end Talmud.CloakPrivacy
