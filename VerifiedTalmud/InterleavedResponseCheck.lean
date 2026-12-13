import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Gittin 7:1:10. Rav Sheshet extends the threefold check to property matters. The text illustrates alternating positive and negative prompts.
MODEL: Count matched items across the three expected yes answers and three expected no answers, preserving order within the underlying test.
-/
namespace Talmud.InterleavedResponseCheck
open Catalog

def test (v : Person) (y n : Nat) := v=«rav-sheshet» ∧ (y=3 ∧ n=3)

theorem criterion (y n : Nat) (a : y≤3) (b : n≤3) :
    test «rav-sheshet» y n ↔ y+n=6 := by
  simp [test] at * <;> grind

theorem boundary (y n : Nat) (a : y≤3) (b : n≤3) (h : y+n=5) :
    ¬test «rav-sheshet» y n ∧ ((y=2 ∧ n=3) ∨ (y=3 ∧ n=2)) := by
  simp [test] at * <;> grind

end Talmud.InterleavedResponseCheck
