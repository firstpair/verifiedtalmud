import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Orlah 2:1:19. The discussion treats three qab in one hundred seah and separately discusses a small addition.
MODEL: Use six qab to the seah. Test the base two-hundredfold ratio without assuming the disputed extra portion is counted directly.
-/
namespace Talmud.OrlahHalfSeahRatio
open Catalog

def test (q s : Nat) := 200*q≤6*s

theorem criterion (q s : Nat) (h : test q s) :
    test (q+3) (s+100) ∧ (test (q+3) s ↔ 200*q+600≤6*s) := by
  simp [test] at * <;> grind

theorem boundary (q : Nat) :
    test q 100 ∧ ¬test (q+1) 100 ↔ q=3 := by
  simp [test] at * <;> grind

end Talmud.OrlahHalfSeahRatio
