import VerifiedTalmud.Catalog

/-!
SOURCE: Ketubot 40b:3. Abaye and Rava derive additional payments for humiliation and impairment beyond the fixed fifty.
MODEL: Measure the two assessed amounts h and i and total t in the same monetary unit. Model the shared additive conclusion without proposing valuation or distribution.
-/
namespace Talmud.FixedFineAdditionalClaims
open Catalog

def test (v w : Person) (h i t : Nat) := v=«abaye» ∧ w=«rava» ∧ (t=50+h+i)

theorem criterion (h i t : Nat) (q : test «abaye» «rava» h i t) :
    (t=50 ↔ h=0 ∧ i=0) ∧ t-h=50+i := by
  simp [test,«abaye»,«rava»] at * <;> grind

theorem boundary (h i t x y : Nat) (q : test «abaye» «rava» h i t) (p : test «abaye» «rava» x y t) :
    (h<x ↔ y<i) ∧ x-h=i-y := by
  simp [test,«abaye»,«rava»] at * <;> grind

end Talmud.FixedFineAdditionalClaims
