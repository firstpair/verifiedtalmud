import VerifiedTalmud.Catalog

/-!
SOURCE: Yevamot 16a:13-14. The account explains how cities omitted by the Babylonian returnees could support the poor in the seventh year.
MODEL: Among originally conquered cities let x and y have and lack renewed consecration respectively. Count only cities available in principle for this relief under the assumption of harvests. Continuing original sanctity would close this route.
-/
namespace Talmud.SeventhYearReliefIntent
open Catalog

def test (l : Prop) (x y n : Nat) := (l ∧ n=0) ∨ (¬l ∧ n+x=x+y)

theorem criterion (x y n : Nat) (h : test False x y n) :
    n=y ∧ (test True x y n ↔ y=0) := by
  simp [test] at * <;> grind

theorem boundary (x y n k : Nat) (h : test False x y n) (q : k≤y) :
    test False (x+k) (y-k) (n-k) ∧ (test False (x+k) (y-k) 0 ↔ k=y) := by
  simp [test] at * <;> omega

end Talmud.SeventhYearReliefIntent
