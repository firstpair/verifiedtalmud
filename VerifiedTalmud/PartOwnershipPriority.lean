import VerifiedTalmud.Catalog

/-!
SOURCE: Chullin 133b:18-21. The comparison with first fleece favors looking to ownership of the obligated part.
MODEL: Track ownership by the potentially liable party of the part and the remaining animal, comparing the two proposed tests solely on this issue.
-/
namespace Talmud.PartOwnershipPriority
open Catalog

def test (p b s : Prop) := (s ∧ p) ∨ (¬s ∧ b)

theorem criterion (p b : Prop) :
    test p b True ∧ ¬test p b False ↔ p ∧ ¬b := by
  simp [test] at * <;> grind

theorem boundary (p b : Prop) :
    (test p b True ↔ test p b False) ↔ (p ↔ b) := by
  simp [test] at * <;> grind

end Talmud.PartOwnershipPriority
