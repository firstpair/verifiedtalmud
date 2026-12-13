import VerifiedTalmud.Catalog

namespace Talmud.ConsumptionOnlyScope
open Catalog

/- SOURCE: Chullin 74b:5.
MODELING: Use the corrected report attributed to Rabbi Oshaya via Rabbi Elazar. Other use represents either stated nonconsumption example. An issue of eating is a necessary condition for the reported dispute. -/

def scope (p : Person) (disputed : Prop) (eating : Prop) := p=«rabbi-oshaya» ∧ (disputed → eating)

def kinds (eating : Prop) (otherUse : Prop) := ¬(eating ∧ otherUse)

theorem noTransfer (disputed : Prop) (eating : Prop) (otherUse : Prop) : scope «rabbi-oshaya» disputed eating → kinds eating otherUse → otherUse → ¬disputed := by
  unfold scope kinds at *
  grind

theorem openDirection (eating : Prop) : scope «rabbi-oshaya» True eating ∧ scope «rabbi-oshaya» False eating ↔ eating := by
  unfold scope at *
  grind

end Talmud.ConsumptionOnlyScope
