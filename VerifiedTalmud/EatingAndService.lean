import VerifiedTalmud.Catalog

namespace Talmud.EatingAndService
open Catalog

/- SOURCE: Zevachim 15b:11–14.
MODELING: Formalize the school argument by comparing the permitted eater's invalid service with another proposed service. Assume a monotone transfer of disqualification as the argument's premise. -/

def exampleCase (eats : Prop) (valid : Prop) := eats ∧ ¬valid

def transfer (eats : Prop) (valid : Prop) (otherValid : Prop) := eats ∧ ¬valid → ¬otherValid

theorem insufficientStatus (eats : Prop) (valid : Prop) : exampleCase eats valid → ¬(eats → valid) := by
  unfold exampleCase at *
  grind

theorem transferRequired (eats : Prop) (valid : Prop) (otherValid : Prop) : exampleCase eats valid → (transfer eats valid otherValid ↔ ¬otherValid) := by
  unfold exampleCase transfer at *
  grind

end Talmud.EatingAndService
