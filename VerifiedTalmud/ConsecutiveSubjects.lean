import VerifiedTalmud.Catalog

namespace Talmud.ConsecutiveSubjects
open Catalog

/- SOURCE: Chullin 78a:15–17.
MODELING: Repetition of the subject adds ordinary animals and the conjunction preserves the consecrated scope. Compare the two proposed restrictive readings. -/

def consecutiveSubjects (ordinary : Prop) (sacred : Prop) (repeated : Prop) (linked : Prop) := (ordinary ∧ repeated) ∨ (sacred ∧ linked)

theorem criterion (ordinary : Prop) (sacred : Prop) : consecutiveSubjects ordinary sacred True True ∧ ¬consecutiveSubjects ordinary sacred True False ↔ sacred ∧ ¬ordinary := by
  unfold consecutiveSubjects at *
  grind

theorem consequence (ordinary : Prop) (sacred : Prop) : consecutiveSubjects ordinary sacred True True ∧ ¬consecutiveSubjects ordinary sacred False True ↔ ordinary ∧ ¬sacred := by
  unfold consecutiveSubjects at *
  grind

end Talmud.ConsecutiveSubjects
