import VerifiedTalmud.Catalog

/-!
SOURCE: Menachot 99b:8-9. The Mishnah invokes ascent without descent to explain the gold table on exit.
MODEL: Use ordinal ranks for the entrance marble table and the two gold placements. Assume the inner table has maximal available rank g and test nondecrease at both transfers.
-/
namespace Talmud.ShowbreadTableOrder
open Catalog

def test (a g b : Nat) := a≤g ∧ g≤b ∧ b≤g

theorem criterion (a g b : Nat) (h : a<g) :
    test a g b ↔ b=g ∧ ¬test b g a := by
  simp [test] at * <;> omega

theorem boundary (a g b k : Nat) (h : test a g b) :
    (test (a+k) g b ↔ k≤g-a) ∧ (test a g (b+k) ↔ k=0) := by
  simp [test] at * <;> omega

end Talmud.ShowbreadTableOrder
