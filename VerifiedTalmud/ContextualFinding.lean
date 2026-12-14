import VerifiedTalmud.Catalog

namespace Talmud.ContextualFinding
open Catalog

/- SOURCE: Arakhin 30b:20.
MODELING: Among the two contexts in Rava’s answer let field denote redemption. Prior means the object was already present at the relevant starting point. Compare temporal eligibility alone. -/

def eligible (p : Person) (field : Prop) (prior : Prop) := p=rava ∧ ¬(field ↔ prior)

theorem oppositeContexts (prior : Prop) : eligible rava True prior ↔ ¬eligible rava False prior := by
  unfold eligible at *
  grind

theorem recovery (field : Prop) (prior : Prop) : eligible rava field prior → ∀ f : Prop, eligible rava f (¬prior) → ¬(field ↔ f) := by
  unfold eligible at *
  grind

end Talmud.ContextualFinding
