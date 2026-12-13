import VerifiedTalmud.Catalog

/-!
SOURCE: Shevuot 42b:14. Rabbi Meir and the sages differ over the oath on ten laden vines with five acknowledged.
MODEL: Contrast treatment as movable with treatment as attached, testing the partial admission condition for a positive whole claim. Extend the numerical pattern illustratively.
-/
namespace Talmud.LadenVineAdmission
open Catalog

def test (v : Person) (r : Prop) (x y : Nat) := v=«rabbi-meir» ∧ (r ∧ 0<y ∧ y<x)

theorem criterion (x y : Nat) :
    test «rabbi-meir» True x y ↔ test «rabbi-meir» True x (x-y) := by
  simp [test] at * <;> grind

theorem boundary (x : Nat) :
    test «rabbi-meir» True x 5 ∧ x-5=5 ↔ x=10 := by
  simp [test] at * <;> grind

end Talmud.LadenVineAdmission
