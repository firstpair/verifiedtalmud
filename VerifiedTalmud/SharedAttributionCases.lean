import VerifiedTalmud.Catalog

namespace Talmud.SharedAttributionCases
open Catalog

/- SOURCE: Niddah 60a:8–9.
MODELING: Track the agreed examples of attribution only. VirginCase includes the qualification about purity of the blood. -/

def examples (guarded : Prop) (firstDay : Prop) (pureDays : Prop) (virginCase : Prop) := (guarded ∧ firstDay) ∨ pureDays ∨ virginCase

theorem necessaryTiming (guarded : Prop) (firstDay : Prop) (pureDays : Prop) (virginCase : Prop) : ¬pureDays → ¬virginCase → (examples guarded firstDay pureDays virginCase ↔ guarded ∧ firstDay) := by
  unfold examples at *
  grind

theorem effectOfAdvancing (guarded : Prop) (pureDays : Prop) (virginCase : Prop) : examples guarded True pureDays virginCase ∧ ¬examples guarded False pureDays virginCase ↔ guarded ∧ ¬pureDays ∧ ¬virginCase := by
  unfold examples at *
  grind

end Talmud.SharedAttributionCases
