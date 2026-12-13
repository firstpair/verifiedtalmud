import VerifiedTalmud.Catalog

/-!
SOURCE: Chullin 6a:8-11. Rav Nahman bar Yitzhak locates the classification in courtyard rights.
MODEL: In the stated historical comparison let s mark the classification under discussion, p public observance in the comparison group, t verbal transfer and r verbal renunciation. Test verbal routes alone.
-/
namespace Talmud.CourtyardLeaseContrast
open Catalog

def test (v : Person) (s p t r : Prop) := v=«rav-nahman-b-yitzhak» ∧ (¬s ∧ p ∧ (t ∨ r))

theorem criterion (s p t r : Prop) :
    test «rav-nahman-b-yitzhak» s p t r ∧ ¬test «rav-nahman-b-yitzhak» s p t False ↔ ¬s ∧ p ∧ ¬t ∧ r := by
  simp [test] at * <;> grind

theorem boundary (s p : Prop) :
    (¬test «rav-nahman-b-yitzhak» s p True True ↔ s ∨ ¬p) ∧ (test «rav-nahman-b-yitzhak» s p True False ↔ test «rav-nahman-b-yitzhak» s p False True) := by
  simp [test] at * <;> grind

end Talmud.CourtyardLeaseContrast
