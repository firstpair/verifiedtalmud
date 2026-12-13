import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Kamma 19b:16. Rav Pappa extends full damage to foods eaten only under pressure.
MODEL: Use doubled money. Contrast full payment for the accepted class with half for a hypothetical unqualified class.
-/
namespace Talmud.UnusualFoodAssessment
open Catalog

def test (v : Person) (a b p : Nat) := v=«rav-pappa» ∧ (p=2*a+b)

theorem criterion (a b p : Nat) (h : test «rav-pappa» a b p) :
    p-(a+b)=a ∧ 2*(a+b)-p=b := by
  simp [test] at * <;> grind

theorem boundary (a b p k : Nat) (h : test «rav-pappa» a b p) (q : k≤b) :
    test «rav-pappa» (a+k) (b-k) (p+k) := by
  simp [test] at * <;> grind

end Talmud.UnusualFoodAssessment
