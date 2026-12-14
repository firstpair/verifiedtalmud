import VerifiedTalmud.Catalog

namespace Talmud.CrossedAssessments
open Catalog

/- SOURCE: Bekhorot 45a:3.
MODELING: Each variable denotes acceptance in one independent priestly qualification example. Pair Yehuda’s first-case report with Rabbi’s second-case report solely for comparison. No ruling on a combined case. -/

def individual (a b : Person) (d h : Prop) := a=«rabbi-yehudah-b-ilai» ∧ b=rabi ∧ d ∧ ¬h

def sages (digits : Prop) (hands : Prop) := ¬digits ∧ hands

theorem noConstantVerdict (digits : Prop) (hands : Prop) : individual «rabbi-yehudah-b-ilai» rabi digits hands ∨ sages digits hands ↔ ¬(digits ↔ hands) := by
  unfold individual sages at *
  grind

theorem discriminatingTestimony (digits : Prop) (hands : Prop) : hands → (individual «rabbi-yehudah-b-ilai» rabi digits hands ∨ sages digits hands) → ¬individual «rabbi-yehudah-b-ilai» rabi digits hands ∧ ¬digits := by
  unfold individual sages at *
  grind

end Talmud.CrossedAssessments
