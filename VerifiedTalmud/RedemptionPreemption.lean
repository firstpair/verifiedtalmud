import VerifiedTalmud.Catalog

/-!
SOURCE: Bekhorot 47b:1-3. Rav Hisda and Rabbah bar Rav Huna dispute the son’s liability when the priestly father dies before the redemption becomes due.
MODEL: Measure completed days since birth, treating thirty completed days as the later branch. Model exemption through either prior acquisition or the disputed inherited defense for this son. Exclude the distinct conversion case.
-/
namespace Talmud.RedemptionPreemption
open Catalog

def test (v : Person) (d : Nat) := (v=«rav-chisda» ∧ 30≤d) ∨ v=«rabbah-b-rav-huna»

theorem criterion (d : Nat) :
    (test «rabbah-b-rav-huna» d ∧ ¬test «rav-chisda» d) ↔ d<30 := by
  simp [test,«rav-chisda»,«rabbah-b-rav-huna»] at * <;> grind

theorem boundary (d k : Nat) (q : ¬test «rav-chisda» d) :
    ((test «rav-chisda» (d+k) ↔ test «rabbah-b-rav-huna» (d+k)) ↔ 30-d≤k) ∧ (test «rav-chisda» (d+k) → 0<k) := by
  simp [test,«rav-chisda»,«rabbah-b-rav-huna»] at * <;> grind

end Talmud.RedemptionPreemption
