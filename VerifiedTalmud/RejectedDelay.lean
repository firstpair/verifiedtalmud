import VerifiedTalmud.Catalog

namespace Talmud.RejectedDelay
open Catalog

/- SOURCE: Jerusalem Talmud Yevamot 4:6:1.
MODELING: The current brother must choose a release or union without deferral to the unavailable alternative. Model the two endings as exclusive and postponement as neither. -/

def rejectedDelay (release : Prop) (union : Prop) (delay : Prop) := ¬delay ∧ (release ∨ union) ∧ ¬(release ∧ union)

theorem criterion (release : Prop) (union : Prop) : rejectedDelay release union False ↔ (release ↔ ¬union) := by
  unfold rejectedDelay at *
  grind

theorem consequence (union : Prop) (delay : Prop) : rejectedDelay False union delay ↔ union ∧ ¬delay := by
  unfold rejectedDelay at *
  grind

end Talmud.RejectedDelay
