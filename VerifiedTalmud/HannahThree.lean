import VerifiedTalmud.Catalog

namespace Talmud.HannahThree
open Catalog

/- SOURCE: Berakhot 31b:14–15.
MODELING: Yose bar Hanina interprets Hannah’s question as denying any failure across the three practices. Treat the alternative descriptions as accounts of the same list. -/

def claim (p : Person) (firstFailure : Prop) (doughFailure : Prop) (lampFailure : Prop) := p=«hannah» ∧ ¬(firstFailure ∨ doughFailure ∨ lampFailure)

theorem residualCheck (firstFailure : Prop) (doughFailure : Prop) (lampFailure : Prop) : ¬firstFailure → ¬doughFailure → (claim «hannah» firstFailure doughFailure lampFailure ↔ ¬lampFailure) := by
  unfold claim at *
  grind

theorem singleException (firstFailure : Prop) (doughFailure : Prop) (lampFailure : Prop) : doughFailure ∨ lampFailure → ¬claim «hannah» firstFailure doughFailure lampFailure := by
  unfold claim at *
  grind

end Talmud.HannahThree
