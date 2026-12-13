import VerifiedTalmud.Catalog

/-!
SOURCE: Ketubot 6a:3-4. Abaye and Rava distinguish an inevitable result in the challenge from the barrel stopper.
MODEL: Model the rejection of a defense based on unintended effects when all realizations give the effect. Count a nonempty finite collection of alternatives without assigning probabilities.
-/
namespace Talmud.StopperInevitability
open Catalog

def test (v w : Person) (a b : Nat) := v=«abaye» ∧ w=«rava» ∧ (0<a ∧ b=a)

theorem criterion (a b x y : Nat) (h : test «abaye» «rava» a b) (_q : y≤x) :
    test «abaye» «rava» (a+x) (b+y) ↔ x=y := by
  simp [test,«abaye»,«rava»] at * <;> grind

theorem boundary (a b x y : Nat) (h : test «abaye» «rava» (a+x) (b+y)) (_q : b≤a) (r : y≤x) (s : 0<a) :
    test «abaye» «rava» a b ∧ (test «abaye» «rava» x y ↔ 0<x) := by
  simp [test,«abaye»,«rava»] at * <;> grind

end Talmud.StopperInevitability
