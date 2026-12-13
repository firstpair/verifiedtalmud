import VerifiedTalmud.Catalog

namespace Talmud.ReversedSolarQuestion
open Catalog

/- SOURCE: Sanhedrin 91b:4.
MODELING: Restrict the comparison to two opposite horizons. Model Rabbi's reversal as asking whether opposite endpoints persist, and Antoninus's clarification as specifically requiring western setting. -/

def opposites (p : Person) (risesEast : Prop) (setsWest : Prop) := p=rabi ∧ (risesEast ↔ setsWest)

def specific (p : Person) (setsWest : Prop) := p=«antoninus1» ∧ setsWest

theorem reversalInvariant (risesEast : Prop) (setsWest : Prop) : (opposites rabi risesEast setsWest ↔ opposites rabi (¬risesEast) (¬setsWest)) ∧ (specific «antoninus1» setsWest ↔ ¬specific «antoninus1» (¬setsWest)) := by
  unfold opposites specific at *
  grind

theorem whichOrientationSurvives (risesEast : Prop) (setsWest : Prop) : opposites rabi risesEast setsWest → (specific «antoninus1» setsWest ↔ risesEast) := by
  unfold opposites specific at *
  grind

end Talmud.ReversedSolarQuestion
