import VerifiedTalmud.Catalog
/-! 15a:19–22. The corrected report concerns the projected date on return from a journey. Restrict to the presumption in this comparison. -/
namespace Talmud.ProjectedPeriod
open Catalog

def permits (p : Person) (due : Bool) := p = «rabbah-bar-bar-chanah» || (p = «rav-huna» && !due)
theorem boundary (d : Bool) :
    (permits «rabbah-bar-bar-chanah» d ≠ permits «rav-huna» d) ↔ d = true := by cases d <;> decide
theorem chronology (a b : Nat) :
    (permits «rav-huna» (decide (a ≤ b)) = permits «rabbah-bar-bar-chanah» (decide (a ≤ b))) ↔ b < a := by
  by_cases h : a ≤ b
  · simp [h, Nat.not_lt.mpr h]; decide
  · simp [h, Nat.lt_of_not_ge h]; decide

end Talmud.ProjectedPeriod
