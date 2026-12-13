import VerifiedTalmud.Catalog

namespace Talmud.EggTransition
open Catalog

/- SOURCE: Beitzah 5b:9–11.
MODELING: Compare a prior permission under Yohanan ben Zakkai’s ordinance with a changed regime after rebuilding. The error is projecting the old practice without checking the new regime. This models the argument of Adda and Shalman, not a ruling by the reformer. -/

def risk (reformer : Person) (copied changed court : Prop) := reformer=«rabban-yochanan-b-zakkai» ∧ copied ∧ changed ∧ ¬court

theorem contrast (p c : Prop) : risk «rabban-yochanan-b-zakkai» p c False ∧ ¬risk «rabban-yochanan-b-zakkai» p c True ↔ p ∧ c := by
  unfold risk at *
  grind

theorem safety (p t : Prop) : ¬risk «rabban-yochanan-b-zakkai» p True t ↔ t ∨ ¬p := by
  unfold risk at *
  grind

end Talmud.EggTransition
