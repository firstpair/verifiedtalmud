import VerifiedTalmud.Catalog

namespace Talmud.GardenRemainder
open Catalog

/- SOURCE: Ketubot 98a:11–12.
MODELING: Measure omitted garden area in quarter-kav seed units under the two thresholds. Hold all other conditions fixed and compare to the field requirement of thirty-six such units. -/

def voidSale (p : Person) (area : Nat) :=
 (p=«rabban-shimon-b-gamliel-(ii)» ∧ (2≤area)) ∨ (p=Person.akiva ∧ (1≤area))

theorem contrast (area : Nat) : voidSale Person.akiva area ∧ ¬voidSale «rabban-shimon-b-gamliel-(ii)» area ↔ area=1 := by
  have ne : «rabban-shimon-b-gamliel-(ii)» ≠ Person.akiva := by decide
  unfold voidSale; grind

theorem intersection (area : Nat) : voidSale «rabban-shimon-b-gamliel-(ii)» area ∧ voidSale Person.akiva area ∧ ¬(36≤area) ↔ 2≤area ∧ area≤35 := by
  have ne : «rabban-shimon-b-gamliel-(ii)» ≠ Person.akiva := by decide
  unfold voidSale; grind

end Talmud.GardenRemainder
