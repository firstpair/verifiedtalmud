import VerifiedTalmud.Catalog

/-!
SOURCE: Arakhin 20a:27. Rabbi Meir’s half-valuation of a vessel is read as half its market assessment, while the Sages void the declaration.
MODEL: Measure the payment in half-units for an integral market value so odd values are represented exactly.
-/
namespace Talmud.HalfVesselAssessment
open Catalog

def test (v : Person) (x p : Nat) := v=«rabbi-meir» ∧ (2*p=2*x)

theorem criterion (x p : Nat) (h : test «rabbi-meir» x p) :
    (p=0 ↔ x=0) ∧ (p%2=1 ↔ x%2=1) := by
  simp [test] at * <;> omega

theorem boundary (x y p q : Nat) (h : test «rabbi-meir» x p) (k : test «rabbi-meir» y q) :
    test «rabbi-meir» (x+y) (p+q) ∧ (p+q=2*x ↔ x=y) := by
  simp [test] at * <;> grind

end Talmud.HalfVesselAssessment
