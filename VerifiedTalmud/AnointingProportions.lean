import VerifiedTalmud.Catalog

namespace Talmud.AnointingProportions
open Catalog

/- SOURCE: Jerusalem Talmud Shekalim 6:1:7.
MODELING: Compare the stated totals for identical complete measures using Meir’s quantities. Oil counts log and spices count the fifteen hundred units in the passage. -/

def account (p : Person) (batches : Nat) (oil : Nat) (spices : Nat) := p=«rabbi-meir» ∧ oil=12*batches ∧ spices=1500*batches

theorem normalizedRelation (batches : Nat) (oil : Nat) (spices : Nat) : account «rabbi-meir» batches oil spices → spices=125*oil := by
  unfold account at *
  grind

theorem indivisibility (batches : Nat) (oil : Nat) (spices : Nat) : account «rabbi-meir» batches oil spices → oil<12 → oil=0 ∧ spices=0 := by
  unfold account at *
  grind

end Talmud.AnointingProportions
