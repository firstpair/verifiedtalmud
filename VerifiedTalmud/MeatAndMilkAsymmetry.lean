import VerifiedTalmud.Catalog

namespace Talmud.MeatAndMilkAsymmetry
open Catalog

/- SOURCE: Chullin 108a:12.
MODELING: Use Rav's verdict for the two components, true meaning prohibited. Test transfer in each direction without completing the objection beyond this unit. -/

def verdict (p : Person) (meat : Prop) (milk : Prop) := p=rav ∧ meat ∧ ¬milk

theorem jointTreatmentExcluded (meat : Prop) (milk : Prop) : verdict rav meat milk → ¬(meat ↔ milk) ∧ ¬(meat → milk) ∧ (milk → meat) := by
  unfold verdict at *
  grind

theorem repairCondition (meat : Prop) (milk : Prop) : verdict rav meat milk → ∀ c : Prop, ((meat ∧ c → milk) ↔ ¬c) := by
  unfold verdict at *
  grind

end Talmud.MeatAndMilkAsymmetry
