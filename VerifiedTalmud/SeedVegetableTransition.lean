import VerifiedTalmud.Catalog

namespace Talmud.SeedVegetableTransition
open Catalog

/- SOURCE: Jerusalem Talmud Sheviit 2:5:9–10.
MODELING: Compare the two new years for the seed itself, whose status is stated even for dual purpose. Assume at least one sowing purpose. -/

def enterSeven (seedPurpose : Prop) := seedPurpose

def enterEight (seedPurpose : Prop) (leafPurpose : Prop) := leafPurpose ∧ ¬seedPurpose

theorem complement (seedPurpose : Prop) (leafPurpose : Prop) : (seedPurpose ∨ leafPurpose) → (enterSeven seedPurpose ↔ ¬enterEight seedPurpose leafPurpose) := by
  unfold enterSeven enterEight at *
  grind

theorem detectingMixedPurpose (seedPurpose : Prop) (leafPurpose : Prop) : leafPurpose → (enterSeven seedPurpose ∧ ¬enterEight seedPurpose leafPurpose ↔ seedPurpose ∧ leafPurpose) := by
  unfold enterSeven enterEight at *
  grind

end Talmud.SeedVegetableTransition
