import VerifiedTalmud.Catalog

namespace Talmud.TitheObstacles
open Catalog

/- SOURCE: Bava Metzia 53b:5.
MODELING: Sheshet treats the clauses as one case. Model only the stated value and wall obstacles to the proposed exits after departure. -/

def caseRule (p : Person) (amount : Nat) (unit : Nat) (entered : Prop) (left : Prop) := p=«rav-sheshet» ∧ amount<unit ∧ entered ∧ left

def available (amount : Nat) (unit : Nat) (walls : Prop) := unit≤amount ∨ walls

theorem returnAlternative (amount : Nat) (unit : Nat) (entered : Prop) (left : Prop) (walls : Prop) : caseRule «rav-sheshet» amount unit entered left → (available amount unit walls ↔ walls) := by
  unfold caseRule available at *
  grind

theorem separateImpediments (amount : Nat) (unit : Nat) (walls : Prop) : ¬walls → (¬available amount unit walls ↔ amount<unit) := by
  unfold available at *
  grind

end Talmud.TitheObstacles
