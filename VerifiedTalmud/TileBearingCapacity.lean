import VerifiedTalmud.Catalog

namespace Talmud.TileBearingCapacity
open Catalog

/- SOURCE: Jerusalem Talmud Eruvin 1:3:2.
MODELING: Measure the strength contrast in supported tiles of equal weight at the stated span. Use forty and twenty as minimum loads only for this comparison. -/

def lengthwise (capacity : Nat) := 40≤capacity

def crosswise (p : Person) (capacity : Nat) := p=«rabban-shimon-b-gamliel-(ii)» ∧ 20≤capacity

theorem disagreementInterval (capacity : Nat) : crosswise «rabban-shimon-b-gamliel-(ii)» capacity ∧ ¬lengthwise capacity ↔ 20≤capacity ∧ capacity≤39 := by
  unfold lengthwise crosswise at *
  grind

theorem strengtheningRequirement (capacity : Nat) (spare : Nat) : crosswise «rabban-shimon-b-gamliel-(ii)» capacity → ¬lengthwise capacity → 40-capacity≤20 ∧ (lengthwise (capacity+spare) ↔ 40-capacity≤spare) := by
  unfold lengthwise crosswise at *
  grind

end Talmud.TileBearingCapacity
