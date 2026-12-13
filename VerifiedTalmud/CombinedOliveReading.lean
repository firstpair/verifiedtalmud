import VerifiedTalmud.Catalog

namespace Talmud.CombinedOliveReading
open Catalog

/- SOURCE: Jerusalem Talmud Pesachim 10:7:3.
MODELING: Use Joshua ben Levi’s combined test for hands only. All amounts share a unit. -/

def joint (p : Person) (piggul : Nat) (leftover : Nat) (olive : Nat) := p=«rabbi-yehoshua-b-levi» ∧ olive≤piggul+leftover

def isolated (piggul : Nat) (leftover : Nat) (olive : Nat) := olive≤piggul ∨ olive≤leftover

theorem combinationGain (piggul : Nat) (leftover : Nat) (olive : Nat) : piggul<olive → (joint «rabbi-yehoshua-b-levi» piggul leftover olive ∧ ¬isolated piggul leftover olive ↔ olive-piggul≤leftover ∧ leftover<olive) := by
  unfold joint isolated at *
  grind

theorem sharpContribution (piggul : Nat) (leftover : Nat) (olive : Nat) : 0<leftover → (joint «rabbi-yehoshua-b-levi» piggul leftover olive ∧ ¬joint «rabbi-yehoshua-b-levi» piggul (leftover-1) olive ↔ piggul+leftover=olive) := by
  unfold joint at *
  grind

end Talmud.CombinedOliveReading
