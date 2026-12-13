import VerifiedTalmud.Catalog

/-!
SOURCE: Sanhedrin 68b:7. Rav Ḥisda excludes a son whose father was himself a minor at his birth.
MODEL: Test this necessary condition alone. Use an abstract date when the father becomes an adult, without imposing a fixed numerical age.
-/
namespace Talmud.ParentalAgeCondition
open Catalog

def test (v : Person) (majority birth : Nat) := v=«rav-chisda» ∧ majority≤birth

theorem alternatives (m a b : Nat)  :
    (¬test «rav-chisda» m a ∧ test «rav-chisda» m b) ↔ a<m ∧ m≤b := by
  simp [test] at * <;> omega

theorem uncertain (a b n : Nat) :
    test «rav-chisda» (max a b) n ↔ test «rav-chisda» a n ∧ test «rav-chisda» b n := by
  simp [test] at * <;> omega

end Talmud.ParentalAgeCondition
