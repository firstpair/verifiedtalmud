import VerifiedTalmud.Catalog

/-!
SOURCE: Sanhedrin 69a:9-10. Rav Huna son of Rav Yehoshua’s reported inference contrasts three months with a third of seven.
MODEL: Reconstruct only the passage’s arithmetic. Express a third of the total duration as complete months plus zero, one or two thirds. No medical conclusion.
-/
namespace Talmud.ThirdPeriodChallenge
open Catalog

def test (v : Person) (duration months thirds : Nat) := v=«rav-huna-b-r-yehoshua» ∧ duration=3*months+thirds ∧ thirds<3

theorem gap (m t : Nat) (h : test «rav-huna-b-r-yehoshua» 7 m t) :
    m=2 ∧ t=1 ∧ 3*3-(3*m+t)=2 := by
  simp [test] at * <;> omega

theorem general (n m t k : Nat) (h : test «rav-huna-b-r-yehoshua» n m t) :
    m<k ↔ n<3*k := by
  simp [test] at * <;> omega

theorem quotient (n m t : Nat) (h : test «rav-huna-b-r-yehoshua» n m t) :
    m=n/3 ∧ t=n%3 := by
  simp [test] at * <;> omega

end Talmud.ThirdPeriodChallenge
