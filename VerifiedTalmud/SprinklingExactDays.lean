import VerifiedTalmud.Catalog

/-!
SOURCE: Kiddushin 62a:6-7. Repetition of third and seventh excludes delaying as well as advancing either date.
MODEL: Compare exact compliance with a proposed lower-bound reading. Restrict to the two ordered dates in the question.
-/
namespace Talmud.SprinklingExactDays
open Catalog

def test (x y : Nat) := x=3 ∧ y=7

theorem criterion (x y : Nat) (h : 3≤x) (q : 7≤y) :
    ¬test x y ↔ 10<x+y := by
  simp [test] at * <;> grind

theorem boundary (x y : Nat) (h : y=x+4) :
    test x y ↔ x+y=10 := by
  simp [test] at * <;> grind

end Talmud.SprinklingExactDays
