import VerifiedTalmud.Catalog

namespace Talmud.ShmuelAndTheTraveler
open Catalog

/- SOURCE: Shabbat 156b:2.
MODELING: Compare the categorical prediction of nonreturn with Shmuel's conditional reply. Check only the recorded outward trip and return. The man's status is not deduced from the outcome. -/

def forecast (departed : Prop) (returned : Prop) := departed → ¬returned

def reply (p : Person) (jewish : Prop) (departed : Prop) (returned : Prop) := p=«shmuel-(amora)» ∧ (jewish ∧ departed → returned)

theorem partialDisagreement (jewish : Prop) (departed : Prop) (returned : Prop) : jewish → departed → ¬(reply «shmuel-(amora)» jewish departed returned ↔ forecast departed returned) := by
  unfold forecast reply at *
  grind

theorem noConverse (departed : Prop) (returned : Prop) : departed → returned → ¬forecast departed returned ∧ reply «shmuel-(amora)» True departed returned ∧ reply «shmuel-(amora)» False departed returned := by
  unfold forecast reply at *
  grind

end Talmud.ShmuelAndTheTraveler
