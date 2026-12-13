import VerifiedTalmud.Catalog

/-!
SOURCE: Niddah 37a:14-16. Both accept that birth does not cancel prior credit. Abaye denies credit for the birth interval and Rava grants it.
MODEL: Count eligible days without a new intervening discharge. Compute remaining days toward seven, not a practical ruling.
-/
namespace Talmud.BirthCredit
open Catalog

def test (v : Person) (prior birth : Nat) := 7-(prior+if v=«rava» then birth else 0)

theorem complete (p b : Nat) :
    (test «rava» p b=0 ∧ 0<test «abaye» p b) ↔ p<7 ∧ 7-p≤b := by
  simp [test,«abaye»,«rava»] at * <;> grind

theorem saturation (p b : Nat) :
    test «abaye» p b-test «rava» p b=min b (7-p) := by
  simp [test,«abaye»,«rava»] at * <;> grind

end Talmud.BirthCredit
