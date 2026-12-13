import VerifiedTalmud.Catalog

namespace Talmud.LowerWall
open Catalog

/- SOURCE: Eruvin 93b:1–3.
MODELING: Test Hisda’s lower-courtyard concession by combining visible heights in handbreadths. Compare with the uncombined ten test. No conclusion on the upper courtyard. -/

def visible (p : Person) (bank : Nat) (wall : Nat) := p=«rav-chisda» ∧ bank+wall≥10

def separateTest (bank : Nat) (wall : Nat) := bank≥10 ∨ wall≥10

theorem compositeGain (bank : Nat) (wall : Nat) : visible «rav-chisda» bank wall → ¬separateTest bank wall → 0<bank ∧ bank<10 ∧ 0<wall ∧ wall<10 := by
  unfold visible separateTest at *
  grind

theorem balancedThreshold (bank : Nat) (wall : Nat) : bank≤5 → wall≤5 → (visible «rav-chisda» bank wall ↔ bank=5 ∧ wall=5) := by
  unfold visible at *
  grind

end Talmud.LowerWall
