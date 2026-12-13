import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Kamma 105b:1. A dilemma contrasts lost leaven’s contingent replacement value with its present worthlessness.
MODEL: Use a nonnegative original value. Compare assessments of a monetary denial, not a ruling on the oath. The first view counts the theft contingency, the other only present worth.
-/
namespace Talmud.LeavenContingentValue
open Catalog

def test (c : Prop) (x y : Nat) := (c ∧ y=x ∨ ¬c ∧ y=0)

theorem criterion (x y : Nat) :
    test True x y ∧ test False x y ↔ x=0 ∧ y=0 := by
  simp [test] at * <;> grind

theorem boundary (c : Prop) (x y : Nat) (h : test c x y) (q : 0<x) :
    (0<y ↔ c) ∧ (y<x ↔ ¬c) := by
  simp [test] at * <;> grind

end Talmud.LeavenContingentValue
