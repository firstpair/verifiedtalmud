import VerifiedTalmud.Catalog

namespace Talmud.OpposingRowDirections
open Catalog

/- SOURCE: Jerusalem Talmud Peah 6:3:1.
MODELING: Compare the described workers starting from the middle with a single worker starting at the end. Hold the direction of the missed sheaf relative to a worker fixed. -/

def forgotten (twoWorkers : Prop) (ahead : Prop) := (twoWorkers ∧ ahead) ∨ (¬twoWorkers ∧ ¬ahead)

theorem changingTheRoute (twoWorkers : Prop) (ahead : Prop) : forgotten twoWorkers ahead ↔ ¬forgotten (¬twoWorkers) ahead := by
  unfold forgotten at *
  grind

theorem twoReversals (twoWorkers : Prop) (ahead : Prop) : forgotten twoWorkers ahead ↔ forgotten (¬twoWorkers) (¬ahead) := by
  unfold forgotten at *
  grind

end Talmud.OpposingRowDirections
