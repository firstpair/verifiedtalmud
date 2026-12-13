import VerifiedTalmud.Catalog

namespace Talmud.ReversedArgument
open Catalog

/- SOURCE: Jerusalem Talmud Pesachim 6:3:1.
MODELING: Treat Eliezer’s proposed argument from a greater restriction to a lesser one as an implication. Akiva’s reversal tests its contrapositive. The final time distinction permits rejecting that bridge without rejecting the fixed-time example. -/

def bridge (p : Person) (greater lesser : Prop) :=
  (p=Person.eliezer ∧ (greater → lesser)) ∨
  (p=Person.akiva ∧ (¬lesser → ¬greater))

theorem reversal (g l : Prop) : bridge Person.eliezer g l ↔ bridge Person.akiva g l := by
  unfold bridge
  grind

theorem failure (g l : Prop) :
    ¬bridge Person.eliezer g l ↔ g ∧ ¬l := by
  have ne : Person.eliezer ≠ Person.akiva := by decide
  unfold bridge
  grind

theorem schedule (earlyG earlyL : Prop) :
    ¬bridge Person.akiva (¬earlyG) (¬earlyL) ↔ ¬earlyG ∧ earlyL := by
  rw [← reversal, failure]
  grind

end Talmud.ReversedArgument
