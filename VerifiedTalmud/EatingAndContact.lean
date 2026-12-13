import VerifiedTalmud.Catalog

namespace Talmud.EatingAndContact
open Catalog

/- SOURCE: Zevachim 99b:3–4.
MODELING: Represent the distinction in Rabbi's ruling transmitted by Yohanan. The antecedent is consumption of third-degree teruma. Food and touch denote permission. -/

def distinction (p : Person) (eaten : Prop) (food : Prop) (touch : Prop) := p=rabi ∧ (eaten → ¬food ∧ touch)

theorem failureOfUniformity (eaten : Prop) (food : Prop) (touch : Prop) : distinction rabi eaten food touch → eaten → ¬(food ↔ touch) := by
  unfold distinction at *
  grind

theorem limitsOfInference (eaten : Prop) (food : Prop) (touch : Prop) : distinction rabi eaten food touch → (touch → food) → ¬eaten := by
  unfold distinction at *
  grind

end Talmud.EatingAndContact
