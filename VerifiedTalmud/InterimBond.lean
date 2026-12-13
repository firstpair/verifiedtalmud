import VerifiedTalmud.Catalog

namespace Talmud.InterimBond
open Catalog

/- SOURCE: Gittin 73b:14–16.
MODELING: For days pending the conditioned outcome distinguish Judah’s definite status from Yose’s unresolved status. Variables represent the two possible statuses retained by an assessment, not actual simultaneous outcomes. -/

def fits (p : Person) (married : Prop) (divorced : Prop) :=
 (p=«rabbi-yehudah-b-ilai» ∧ (married ∧ ¬divorced)) ∨ (p=«rabbi-yose-b-chalafta» ∧ (married ∧ divorced))

theorem contrast (married : Prop) (divorced : Prop) : fits «rabbi-yehudah-b-ilai» married divorced ∨ fits «rabbi-yose-b-chalafta» married divorced ↔ married := by
  have ne : «rabbi-yehudah-b-ilai» ≠ «rabbi-yose-b-chalafta» := by decide
  unfold fits; grind

theorem intersection (married : Prop) (divorced : Prop) : ¬(fits «rabbi-yehudah-b-ilai» married divorced ∧ fits «rabbi-yose-b-chalafta» married divorced) := by
  have ne : «rabbi-yehudah-b-ilai» ≠ «rabbi-yose-b-chalafta» := by decide
  unfold fits; grind

end Talmud.InterimBond
