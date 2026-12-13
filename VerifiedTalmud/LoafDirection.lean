import VerifiedTalmud.Catalog

namespace Talmud.LoafDirection
open Catalog

/- SOURCE: Sotah 4b:5.
MODELING: Rava’s reading as a directed implication to eventual need. Contrast its converse, without assuming poverty establishes conduct. -/

def reading (p : Person) (misconduct : Prop) (poverty : Prop) := p=rava ∧ (misconduct → poverty)

def reverseClaim (misconduct : Prop) (poverty : Prop) := poverty → misconduct

theorem converseGap (misconduct : Prop) (poverty : Prop) : reading rava misconduct poverty ∧ ¬reverseClaim misconduct poverty ↔ poverty ∧ ¬misconduct := by
  unfold reading reverseClaim at *
  grind

theorem reversedCountercase (misconduct : Prop) (poverty : Prop) : reverseClaim misconduct poverty ∧ ¬reading rava misconduct poverty ↔ misconduct ∧ ¬poverty := by
  unfold reading reverseClaim at *
  grind

end Talmud.LoafDirection
