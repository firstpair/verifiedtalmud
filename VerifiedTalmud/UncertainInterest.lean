import VerifiedTalmud.Catalog

namespace Talmud.UncertainInterest
open Catalog

/- SOURCE: Bava Metzia 65b:7.
MODELING: Apply Huna son of Joshua’s objection using Judah’s uncertain-interest permission. Require only that blanket denial be excluded when the leniency applies. -/

def denial (firstUse : Prop) (secondUse : Prop) := ¬firstUse ∧ ¬secondUse

def objection (p : Person) (uncertain : Prop) (firstUse : Prop) (secondUse : Prop) := p=«rav-huna-b-r-yehoshua» ∧ (uncertain → firstUse ∨ secondUse)

theorem attributionObstacle (uncertain : Prop) (firstUse : Prop) (secondUse : Prop) : denial firstUse secondUse → (objection «rav-huna-b-r-yehoshua» uncertain firstUse secondUse ↔ ¬uncertain) := by
  unfold denial objection at *
  grind

theorem unresolvedAllocation (uncertain : Prop) (firstUse : Prop) (secondUse : Prop) : objection «rav-huna-b-r-yehoshua» uncertain firstUse secondUse → uncertain → ¬firstUse → secondUse := by
  unfold objection at *
  grind

end Talmud.UncertainInterest
