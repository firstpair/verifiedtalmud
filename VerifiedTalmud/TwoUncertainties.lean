import VerifiedTalmud.Catalog

namespace Talmud.TwoUncertainties
open Catalog

/- SOURCE: Yevamot 83b:7.
MODELING: Read Rabbi Yose son of Rabbi Yehuda's concern as two distinct unresolved possibilities. Disqualification denotes the additional possibility within the male branch. -/

def concern (p : Person) (femalePossible : Prop) (malePossible : Prop) (disqualifiedPossible : Prop) := p=«rabbi-yose-b-yehudah» ∧ (femalePossible ∨ malePossible ∧ disqualifiedPossible)

theorem residualConcern (femalePossible : Prop) (malePossible : Prop) (disqualifiedPossible : Prop) : ¬femalePossible → (concern «rabbi-yose-b-yehudah» femalePossible malePossible disqualifiedPossible ↔ malePossible ∧ disqualifiedPossible) := by
  unfold concern at *
  grind

theorem exhaustiveAlternatives (femalePossible : Prop) (malePossible : Prop) (disqualifiedPossible : Prop) : femalePossible ∨ malePossible → ¬concern «rabbi-yose-b-yehudah» femalePossible malePossible disqualifiedPossible → malePossible ∧ ¬disqualifiedPossible ∧ ¬femalePossible := by
  unfold concern at *
  grind

end Talmud.TwoUncertainties
