import VerifiedTalmud.Catalog

namespace Talmud.DifferentTitheOrders
open Catalog

/- SOURCE: Bekhorot 11b:7–8.
MODELING: Compare Abaye's tension with Dimi's proposed separation of great teruma and the teruma of the tithe. Restrict to the paired certain cases. -/

def reading (p : Person) (great : Prop) (give : Prop) := p=«rav-dimi» ∧ (give ↔ great)

def uniform (give : Prop) := give

theorem limitOfUniformTreatment (great : Prop) (give : Prop) : reading «rav-dimi» great give → (¬uniform give ↔ ¬great) := by
  unfold reading uniform at *
  grind

theorem reconciliation (great : Prop) (give : Prop) : reading «rav-dimi» great give → ∀ g : Prop, reading «rav-dimi» g (¬give) → ¬(g ↔ great) := by
  unfold reading at *
  grind

end Talmud.DifferentTitheOrders
