import VerifiedTalmud.Catalog

namespace Talmud.PurchaserLienOrigins
open Catalog

/- SOURCE: Bava Batra 175b:6–9.
MODELING: Compare Ulla's purchaser protection and Rabba's credit rationale for collecting from encumbered property. Torah denotes baseline authority to collect, collect the adjusted result. Only these two accounts are tested. -/

def ullaRule (p : Person) (written : Prop) (torah : Prop) (collect : Prop) := p=«ulla» ∧ torah ∧ (collect ↔ torah ∧ written)

def rabbaRule (p : Person) (written : Prop) (torah : Prop) (collect : Prop) := p=«rabbah-b-nachmani» ∧ ¬torah ∧ (collect ↔ torah ∨ written)

theorem convergentOutcome (written : Prop) (torah : Prop) (collect : Prop) : ullaRule «ulla» written torah collect ∨ rabbaRule «rabbah-b-nachmani» written torah collect → (collect ↔ written) := by
  unfold ullaRule rabbaRule at *
  grind

theorem directionOfIntervention (written : Prop) (torah : Prop) (collect : Prop) : ullaRule «ulla» written torah collect ∨ rabbaRule «rabbah-b-nachmani» written torah collect → (¬(torah ↔ collect) ↔ (ullaRule «ulla» written torah collect ∧ ¬written) ∨ (rabbaRule «rabbah-b-nachmani» written torah collect ∧ written)) := by
  unfold ullaRule rabbaRule at *
  grind

end Talmud.PurchaserLienOrigins
