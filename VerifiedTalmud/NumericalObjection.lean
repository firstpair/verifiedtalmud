import VerifiedTalmud.Catalog

namespace Talmud.NumericalObjection
open Catalog

/- SOURCE: Jerusalem Talmud Sanhedrin 6:3:7.
MODELING: Analyze only the numerical comparison put to Yehuda ben Pazi. No evidentiary weight is assigned to the parties. -/

def meeting (p : Person) (observer : Nat) (pair : Nat) := p=«rabbi-yehudah-b-pazi» ∧ observer=1 ∧ pair=2

theorem balance (observer : Nat) (pair : Nat) (more : Nat) : meeting «rabbi-yehudah-b-pazi» observer pair → (observer+more=pair ↔ more=1) ∧ (pair<observer+more ↔ 2≤more) := by
  unfold meeting at *
  grind

theorem howStrongIsTheMajority (observer : Nat) (pair : Nat) : meeting «rabbi-yehudah-b-pazi» observer pair → 3*pair=2*(observer+pair) ∧ observer+1=pair := by
  unfold meeting at *
  grind

end Talmud.NumericalObjection
