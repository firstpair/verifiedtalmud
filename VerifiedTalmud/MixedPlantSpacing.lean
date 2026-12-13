import VerifiedTalmud.Catalog

namespace Talmud.MixedPlantSpacing
open Catalog

/- SOURCE: Jerusalem Talmud Kilayim 2:8:1.
MODELING: Compare the two mixed orders only. Area and six denote satisfaction of the two respective measures, without converting area into length. -/

def ordinary (area : Prop) := area

def exceptional (p : Person) (vegetableInGrain : Prop) (grainInVegetable : Prop) (area : Prop) (six : Prop) := p=Person.eliezer ∧ ((vegetableInGrain ∧ six) ∨ (grainInVegetable ∧ area))

theorem orientationMatters (vegetableInGrain : Prop) (grainInVegetable : Prop) (area : Prop) (six : Prop) : ¬(vegetableInGrain ↔ grainInVegetable) → (¬(ordinary area ↔ exceptional Person.eliezer vegetableInGrain grainInVegetable area six) ↔ vegetableInGrain ∧ ¬(area ↔ six)) := by
  unfold ordinary exceptional at *
  grind

theorem reversingTheCropOrder (area : Prop) (six : Prop) : six → ¬area → exceptional Person.eliezer True False area six ∧ ¬exceptional Person.eliezer False True area six := by
  unfold exceptional at *
  grind

end Talmud.MixedPlantSpacing
