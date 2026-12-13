import VerifiedTalmud.Catalog

namespace Talmud.RedemptionPriceException
open Catalog

/- SOURCE: Bekhorot 9b:5–6.
MODELING: Compare Ulla's proposed unconditional inference with the restriction to below-value redemption. A required lamb means the specific redemption constraint applies. -/

def broad (p : Person) (due : Prop) (permitted : Prop) := p=«ulla» ∧ (due → ¬permitted)

def limited (due : Prop) (full : Prop) (lamb : Prop) (permitted : Prop) := due ∧ ¬full ∧ lamb → ¬permitted

theorem restrictionPreserved (due : Prop) (full : Prop) (lamb : Prop) (permitted : Prop) : broad «ulla» due permitted → limited due full lamb permitted := by
  unfold broad limited at *
  grind

theorem counterexampleClass (due : Prop) (full : Prop) (lamb : Prop) (permitted : Prop) : ¬broad «ulla» due permitted → (limited due full lamb permitted ↔ full ∨ ¬lamb) := by
  unfold broad limited at *
  grind

end Talmud.RedemptionPriceException
