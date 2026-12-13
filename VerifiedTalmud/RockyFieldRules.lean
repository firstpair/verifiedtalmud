import VerifiedTalmud.Catalog

namespace Talmud.RockyFieldRules
open Catalog

/- SOURCE: Arakhin 14b:6–7.
MODELING: Separate Pappa's sowing criterion for scheduled valuation from field status for release at Jubilee. Other aspects of ancestral status are fixed. -/

def schedule (p : Person) (field : Prop) (sowable : Prop) := p=«rav-pappa» ∧ field ∧ sowable

def release (field : Prop) (redeemed : Prop) := field ∧ ¬redeemed

theorem residualFieldRule (field : Prop) (sowable : Prop) (redeemed : Prop) : release field redeemed ∧ ¬schedule «rav-pappa» field sowable ↔ field ∧ ¬redeemed ∧ ¬sowable := by
  unfold schedule release at *
  grind

theorem oppositeOutcome (field : Prop) (sowable : Prop) (redeemed : Prop) : schedule «rav-pappa» field sowable ∧ ¬release field redeemed ↔ field ∧ sowable ∧ redeemed := by
  unfold schedule release at *
  grind

end Talmud.RockyFieldRules
