import VerifiedTalmud.Catalog

/-!
SOURCE: Eruvin 31b:4-5. Rav Pappa challenges the stalk exemption by extending it to a heap and Abaye invokes the inclusive verse.
MODEL: Compare the stalk-only rule with the proposed generalization, assuming first tithe before prior heave. Distinguish already piled grain from unpiled stalks.
-/
namespace Talmud.StalkAndHeapQuestion
open Catalog

def test (v w : Person) (p h x : Prop) := v=«rav-pappa» ∧ w=«abaye» ∧ (p ∧ (¬h ∨ x))

theorem criterion (p h : Prop) :
    test «rav-pappa» «abaye» p h True ∧ ¬test «rav-pappa» «abaye» p h False ↔ p ∧ h := by
  simp [test,«rav-pappa»,«abaye»] at * <;> grind

theorem boundary (p x : Prop) :
    (test «rav-pappa» «abaye» p False x ↔ test «rav-pappa» «abaye» p True x) ↔ (p → x) := by
  simp [test,«rav-pappa»,«abaye»] at * <;> grind

end Talmud.StalkAndHeapQuestion
