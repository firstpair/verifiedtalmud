import VerifiedTalmud.Catalog

namespace Talmud.DivergentChambers
open Catalog

/- SOURCE: Niddah 27a:9–11.
MODELING: Compare Rabbi Meir's answers about impurity of the two rooms with his colleagues' proposed transfer of the outer finding. Stability here means transfer in that direction. -/

def answers (p : Person) (inner : Prop) (outer : Prop) := p=«rabbi-meir» ∧ inner ∧ ¬outer

def argument (inner : Prop) (outer : Prop) (stable : Prop) := stable → (¬outer → ¬inner)

theorem requiredChange (inner : Prop) (outer : Prop) (stable : Prop) : answers «rabbi-meir» inner outer → (argument inner outer stable ↔ ¬stable) := by
  unfold answers argument at *
  grind

theorem forceOfAnalogy (inner : Prop) (outer : Prop) (stable : Prop) : argument inner outer stable → stable → ¬outer → ¬inner ∧ ¬answers «rabbi-meir» inner outer := by
  unfold answers argument at *
  grind

end Talmud.DivergentChambers
