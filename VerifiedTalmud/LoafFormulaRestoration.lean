import VerifiedTalmud.Catalog

/-!
SOURCE: Eruvin 30a:12-17. Rav Huna reports Rav’s distinction between a promise against eating and forbidding the loaf to oneself.
MODEL: Contrast that distinction with the proposed restoration at the end of the passage. Restrict the comparison to a private loaf without actual dedication.
-/
namespace Talmud.LoafFormulaRestoration
open Catalog

def test (v w : Person) (a d r : Prop) := v=«rav-huna» ∧ w=«rav» ∧ (¬d ∧ (¬a ∨ r))

theorem criterion (a d : Prop) :
    test «rav-huna» «rav» a d True ∧ ¬test «rav-huna» «rav» a d False ↔ a ∧ ¬d := by
  simp [test,«rav-huna»,«rav»] at * <;> grind

theorem boundary (d r : Prop) :
    (test «rav-huna» «rav» True d r ∧ test «rav-huna» «rav» False d r) ↔ r ∧ ¬d := by
  simp [test,«rav-huna»,«rav»] at * <;> grind

end Talmud.LoafFormulaRestoration
