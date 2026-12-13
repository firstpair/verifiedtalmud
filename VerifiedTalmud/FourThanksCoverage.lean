import VerifiedTalmud.Catalog

/-!
SOURCE: Berakhot 54b:12-16. Rav Yehuda transmits Rav’s four grounds for thanksgiving after deliverance.
MODEL: Let s and d represent completed sea and desert journeys, i recovery and p release. Track presence of any listed ground without counting blessings for overlap.
-/
namespace Talmud.FourThanksCoverage
open Catalog

def test (v w : Person) (s d i p : Prop) := v=«rav-yehudah-b-yechezkel» ∧ w=«rav» ∧ (s ∨ d ∨ i ∨ p)

theorem criterion (s d i p : Prop) :
    test «rav-yehudah-b-yechezkel» «rav» s d i p ∧ ¬test «rav-yehudah-b-yechezkel» «rav» False False i p ↔ (s ∨ d) ∧ ¬i ∧ ¬p := by
  simp [test,«rav-yehudah-b-yechezkel»,«rav»] at * <;> grind

theorem boundary (s d i p : Prop) :
    test «rav-yehudah-b-yechezkel» «rav» False False i p ∧ test «rav-yehudah-b-yechezkel» «rav» s d False False ↔ (s ∨ d) ∧ (i ∨ p) := by
  simp [test,«rav-yehudah-b-yechezkel»,«rav»] at * <;> grind

end Talmud.FourThanksCoverage
