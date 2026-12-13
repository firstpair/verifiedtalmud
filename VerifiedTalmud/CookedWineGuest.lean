import VerifiedTalmud.Catalog

namespace Talmud.CookedWineGuest
open Catalog

/- SOURCE: Jerusalem Talmud Terumot 8:3:5.
MODELING: Ammi’s counterfactual offer, contrasted with the refusal despite a willing guest. Limit to this episode. -/

def policy (p : Person) (exposed : Prop) (offered : Prop) := p=«rabbi-ammi» ∧ (¬exposed → offered) ∧ (exposed → ¬offered)

theorem recoverExposure (exposed : Prop) (offered : Prop) : policy «rabbi-ammi» exposed offered → (¬offered ↔ exposed) := by
  unfold policy at *
  grind

theorem volunteeringInsufficient (exposed : Prop) (offered : Prop) (willing : Prop) : policy «rabbi-ammi» exposed offered → willing → (¬(willing → offered) ↔ exposed) := by
  unfold policy at *
  grind

end Talmud.CookedWineGuest
