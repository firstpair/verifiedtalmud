import VerifiedTalmud.Catalog

namespace Talmud.AdulthoodDispute
open Catalog

/- SOURCE: Yevamot 59a:10–12.
MODELING: Isolate the age qualification in the opposing priestly marriage readings. Assume all other requirements independently satisfied or not as one input. -/

def adulthoodDispute (p : Person) (adult : Prop) (other : Prop) :=
 (p=«rabbi-meir» ∧ (¬adult ∧ other)) ∨ (p=«shimon-bar-yochai» ∧ (other))

theorem contrast (adult : Prop) (other : Prop) : adulthoodDispute «shimon-bar-yochai» adult other ∧ ¬adulthoodDispute «rabbi-meir» adult other ↔ adult ∧ other := by
  have ne : «rabbi-meir» ≠ «shimon-bar-yochai» := by decide
  unfold adulthoodDispute; grind

theorem intersection (adult : Prop) (other : Prop) : ¬adulthoodDispute «rabbi-meir» adult other ∧ ¬adulthoodDispute «shimon-bar-yochai» adult other ↔ ¬other := by
  have ne : «rabbi-meir» ≠ «shimon-bar-yochai» := by decide
  unfold adulthoodDispute; grind

end Talmud.AdulthoodDispute
