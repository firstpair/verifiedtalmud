import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Terumot 4:4:5. Haggai compares an order for one portion enlarged to two and then three with the grain case. The answer distinguishes when agency ends.
MODEL: Index items starting at one. Compare continuing authority for each grain with authority exhausted by the first portion.
-/
namespace Talmud.HeaveAgencyContrast
open Catalog

def test (v : Person) (grain : Prop) (item : Nat) := v=«rabbi-haggai» ∧ 1≤item ∧ (grain ∨ item=1)

theorem criterion (i : Nat) :
    test «rabbi-haggai» True i ∧ ¬test «rabbi-haggai» False i ↔ 2≤i := by
  simp [test] at * <;> grind

theorem boundary (i j : Nat) (_h : i<j) :
    test «rabbi-haggai» False i ∧ test «rabbi-haggai» True j ∧ ¬test «rabbi-haggai» False j ↔ i=1 := by
  simp [test] at * <;> grind

end Talmud.HeaveAgencyContrast
