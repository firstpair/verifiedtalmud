import VerifiedTalmud.Catalog

namespace Talmud.SquareRequirement
open Catalog

/- SOURCE: Sanhedrin 45b:17–18.
MODELING: Ishmael and Akiva differ about whether a square must preexist or may be newly provided. Compare only the time at which a textual condition must hold. -/

def squareRequirement (p : Person) (prior : Prop) (now : Prop) :=
 (p=«rabbi-yishmael-b-elisha» ∧ (prior)) ∨ (p=Person.akiva ∧ (prior ∨ now))

theorem contrast (prior : Prop) (now : Prop) : squareRequirement Person.akiva prior now ∧ ¬squareRequirement «rabbi-yishmael-b-elisha» prior now ↔ now ∧ ¬prior := by
  have ne : «rabbi-yishmael-b-elisha» ≠ Person.akiva := by decide
  unfold squareRequirement; grind

theorem intersection (prior : Prop) (now : Prop) : (squareRequirement «rabbi-yishmael-b-elisha» prior now ↔ squareRequirement Person.akiva prior now) ↔ (now → prior) := by
  have ne : «rabbi-yishmael-b-elisha» ≠ Person.akiva := by decide
  unfold squareRequirement; grind

end Talmud.SquareRequirement
