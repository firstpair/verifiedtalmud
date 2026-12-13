import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Shevuot 6:1:3. Shmuel’s two needles with one admitted are qualified by separate perutah values for admission and residual claim.
MODEL: Compare a total-value test to the stated separate minima using integral perutot, apart from the further school comparison.
-/
namespace Talmud.TwoNeedleValues
open Catalog

def test (v : Person) (a b : Nat) := v=«shmuel-(amora)» ∧ (1≤a ∧ 1≤b)

theorem criterion (a b : Nat) (h : a+b=2) :
    test «shmuel-(amora)» a b ↔ a=b := by
  simp [test] at * <;> grind

theorem boundary (a b : Nat) (_h : a+b≥2) :
    ¬test «shmuel-(amora)» a b ↔ a=0 ∨ b=0 := by
  simp [test] at * <;> grind

end Talmud.TwoNeedleValues
