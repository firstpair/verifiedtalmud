import VerifiedTalmud.Catalog

/-!
SOURCE: Sukkah 26a:3. Rav Hisda and Rabbah bar Rav Huna invoke the mission exemption despite stopping to sleep.
MODEL: Compare exemption for a selected period on account of travel in that period or a continuing mitzva mission. Assume no unrelated exemptions.
-/
namespace Talmud.MissionTravelCoverage
open Catalog

def test (v w : Person) (m d n p : Prop) := v=«rav-chisda» ∧ w=«rabbah-b-rav-huna» ∧ (m ∨ (p ∧ d ∨ ¬p ∧ n))

theorem criterion (m d n : Prop) :
    test «rav-chisda» «rabbah-b-rav-huna» m d n True ∧ test «rav-chisda» «rabbah-b-rav-huna» m d n False ↔ m ∨ d ∧ n := by
  simp [test,«rav-chisda»,«rabbah-b-rav-huna»] at * <;> grind

theorem boundary (m d n : Prop) (h : ¬n) (q : test «rav-chisda» «rabbah-b-rav-huna» m d n False) :
    m ∧ test «rav-chisda» «rabbah-b-rav-huna» m False n True := by
  simp [test,«rav-chisda»,«rabbah-b-rav-huna»] at * <;> grind

end Talmud.MissionTravelCoverage
