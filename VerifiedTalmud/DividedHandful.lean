import VerifiedTalmud.Catalog

namespace Talmud.DividedHandful
open Catalog

/- SOURCE: Menachot 26b:7.
MODELING: Compare the interpretations only on divided offerings of two or more increments. Assume all other conditions fixed. Count increments without supplying an independent minimum volume. -/

def limited (p : Person) (portions : Nat) := p=«rabbi-yehoshua-b-levi» ∧ portions=2

def extended (p : Person) (portions : Nat) := p=«rabbi-yochanan-b-napacha» ∧ 2≤portions

theorem subdividingAValidPair (portions : Nat) (extra : Nat) : limited «rabbi-yehoshua-b-levi» portions → 0<extra → extended «rabbi-yochanan-b-napacha» (portions+extra) ∧ ¬limited «rabbi-yehoshua-b-levi» (portions+extra) := by
  unfold limited extended at *
  grind

theorem recoveringAgreement (portions : Nat) : extended «rabbi-yochanan-b-napacha» portions → ¬limited «rabbi-yehoshua-b-levi» portions → (limited «rabbi-yehoshua-b-levi» (portions-1) ↔ portions=3) := by
  unfold limited extended at *
  grind

end Talmud.DividedHandful
