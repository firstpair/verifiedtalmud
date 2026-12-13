import VerifiedTalmud.Catalog

namespace Talmud.VinegarDistinctionReading
open Catalog

/- SOURCE: Jerusalem Talmud Shabbat 14:4:3.
MODELING: Model the second reconciliation as limiting the stricter case to heave vinegar after dipping. No medical claim or decision between the two explanations. -/

def ordinary (swallow : Prop) := swallow

def qualified (swallow : Prop) (heave : Prop) (dipped : Prop) := swallow ∧ ¬(heave ∧ dipped)

theorem exceptionalCase (swallow : Prop) (heave : Prop) (dipped : Prop) : ordinary swallow ∧ ¬qualified swallow heave dipped ↔ swallow ∧ heave ∧ dipped := by
  unfold ordinary qualified at *
  grind

theorem whenPriorUseMatters (swallow : Prop) (heave : Prop) : ¬(qualified swallow heave True ↔ qualified swallow heave False) ↔ swallow ∧ heave := by
  unfold qualified at *
  grind

end Talmud.VinegarDistinctionReading
