import VerifiedTalmud.Catalog

/-!
SOURCE: Gittin 67b:19-20. Rav Sheshet restores the withheld leg after the three displayed legs have been supplemented.
MODEL: Assume four legs per animal and count every piece displayed as a distinct whole leg. The count tests common origin alone.
-/
namespace Talmud.FifthPortionTest
open Catalog

def test (v : Person) (h s : Nat) := v=«rav-sheshet» ∧ (h≤4 ∧ 4-h+s+h=4)

theorem criterion (h s : Nat) (q : h≤4) :
    test «rav-sheshet» h s ↔ s=0 := by
  simp [test] at * <;> grind

theorem boundary (h s : Nat) (q : h≤4) (p : 4-h+s=4) (r : ¬test «rav-sheshet» h s) :
    s=h ∧ 0<h := by
  simp [test] at * <;> grind

end Talmud.FifthPortionTest
