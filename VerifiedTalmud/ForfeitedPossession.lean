import VerifiedTalmud.Catalog

namespace Talmud.ForfeitedPossession
open Catalog

/- SOURCE: Sotah 9b:3.
MODELING: Use two explicit examples from the baraita, Cain and Korah. Test the twofold pattern of failed acquisition and lost holdings without importing motives from the English gloss. -/

def instanceOf (who : Person) (sought obtained retained : Prop) := (who=«cain» ∨ who=«korach») ∧ sought ∧ ¬obtained ∧ ¬retained

theorem losingWhatWasHeld (sought : Prop) (obtained : Prop) (retained : Prop) : sought → ¬obtained → (¬instanceOf «cain» sought obtained retained ↔ retained) := by
  unfold instanceOf at *
  grind

theorem bothConsequencesMatter  : ¬instanceOf «korach» True False True ∧ ¬instanceOf «korach» True True False ∧ instanceOf «korach» True False False := by
  unfold instanceOf at *
  grind

end Talmud.ForfeitedPossession
