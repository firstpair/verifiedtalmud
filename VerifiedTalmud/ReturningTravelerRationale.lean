import VerifiedTalmud.Catalog

/-!
SOURCE: Pesachim 51a:10-11. Abaye explains the traveler’s exemption by the direction of travel while Rav Ashi appeals to intention to return.
MODEL: Test permission to retain a lenient home custom against a stricter local one. The first two flags mark origin and destination in the Land. Only evaluate Rav Ashi’s reason on the reported route to Babylonia.
-/
namespace Talmud.ReturningTravelerRationale
open Catalog

def test (v : Person) (o d r : Prop) := o ∧ ¬d ∧ (v=«abaye» ∨ v=«rav-ashi» ∧ r)

theorem criterion (r : Prop) :
    (test «abaye» True False r ∧ ¬test «rav-ashi» True False r) ↔ ¬r := by
  simp [test,«abaye»,«rav-ashi»] at * <;> grind

theorem boundary (o d r : Prop) :
    ((test «abaye» o d r ∨ test «abaye» d o r) ∧ ¬(test «abaye» o d r ∧ test «abaye» d o r)) ↔ ¬(o ↔ d) := by
  simp [test,«abaye»,«rav-ashi»] at * <;> grind

end Talmud.ReturningTravelerRationale
