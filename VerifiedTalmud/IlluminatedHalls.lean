import VerifiedTalmud.Catalog

namespace Talmud.IlluminatedHalls
open Catalog

/- SOURCE: Jerusalem Talmud Pesachim 1:1:8.
MODELING: Separate Jeremiah's question as reformulated from the obvious need to check where food enters. Treat the daytime candle option as unresolved and conditional on eligibility here. -/

def premises (p : Person) (food : Prop) (bright : Prop) (mustCheck : Prop) (daytime : Prop) := p=«rabbi-yirmeyah» ∧ (food → mustCheck) ∧ (daytime → bright ∧ mustCheck)

theorem remainingChoice (food : Prop) (bright : Prop) (mustCheck : Prop) : food → (premises «rabbi-yirmeyah» food bright mustCheck True ∧ premises «rabbi-yirmeyah» food bright mustCheck False ↔ bright ∧ mustCheck) := by
  unfold premises at *
  grind

theorem distinguishingGrounds (food : Prop) (bright : Prop) (mustCheck : Prop) (daytime : Prop) : premises «rabbi-yirmeyah» food bright mustCheck daytime → ¬mustCheck → ¬food ∧ ¬daytime := by
  unfold premises at *
  grind

end Talmud.IlluminatedHalls
