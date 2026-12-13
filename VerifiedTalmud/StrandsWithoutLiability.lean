import VerifiedTalmud.Catalog

/-!
SOURCE: Chullin 92b:13. Rav Sheshet reports prohibition without liability for two kinds of strands.
MODEL: Test the proposed sufficiency of prohibition for liability across two examples, retaining the distinction from necessity.
-/
namespace Talmud.StrandsWithoutLiability
open Catalog

def test (v : Person) (p l q r : Prop) := v=«rav-sheshet» ∧ ((p → l) ∧ (q → r))

theorem criterion (p l q r : Prop) :
    ¬test «rav-sheshet» p l q r ↔ (p ∧ ¬l) ∨ (q ∧ ¬r) := by
  simp [test] at * <;> grind

theorem boundary (q r : Prop) :
    ¬test «rav-sheshet» True False q r ∧ (test «rav-sheshet» False True r q ↔ (r → q)) := by
  simp [test] at * <;> grind

end Talmud.StrandsWithoutLiability
