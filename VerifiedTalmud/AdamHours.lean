import VerifiedTalmud.Catalog

namespace Talmud.AdamHours
open Catalog

/- SOURCE: Sanhedrin 38b:2.
MODELING: Use the twelve one-based hours of Adam’s narrative and count elapsed hours since naming in the sixth. The prohibition comes in hour nine. -/

def sequence (p : Person) (hour : Nat) (elapsed : Nat) := p=«adam» ∧ hour=6+elapsed ∧ hour≤12

theorem secondHalf (hour : Nat) (elapsed : Nat) : sequence «adam» hour elapsed → elapsed≤6 := by
  unfold sequence at *
  grind

theorem commandBoundary (hour : Nat) (elapsed : Nat) : sequence «adam» hour elapsed → (9<hour ↔ 4≤elapsed) := by
  unfold sequence at *
  grind

end Talmud.AdamHours
