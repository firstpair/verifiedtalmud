import VerifiedTalmud.Catalog

namespace Talmud.RoyalRationales
open Catalog

/- SOURCE: Sanhedrin 21b:16–17.
MODELING: Model the two confidence claims as conditionals about Solomon and the citations as counterinstances in Rabbi Yitzhak's reading. Do not generalize either historical outcome into an exceptionless law. -/

def forecast (p : Person) (wives : Prop) (horses : Prop) (turns : Prop) (returns : Prop) := p=«king-solomon» ∧ (wives → ¬turns) ∧ (horses → ¬returns)

theorem failureTest (wives : Prop) (horses : Prop) (turns : Prop) (returns : Prop) : ¬forecast «king-solomon» wives horses turns returns ↔ (wives ∧ turns) ∨ (horses ∧ returns) := by
  unfold forecast at *
  grind

theorem independentFailures (wives : Prop) (horses : Prop) (turns : Prop) (returns : Prop) : turns → returns → (forecast «king-solomon» wives horses turns returns ↔ ¬wives ∧ ¬horses) := by
  unfold forecast at *
  grind

end Talmud.RoyalRationales
