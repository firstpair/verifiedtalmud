import VerifiedTalmud.Catalog

/-!
SOURCE: Gittin 70b:16-18. Rav Yosef bar Minyumi transmits Rav Nahman’s mixed questions, specified in the reply as no yes yes no no yes.
MODEL: Test the proposed six correct responses against fixed patterns. Passing is not treated as a sufficient diagnostic of agency.
-/
namespace Talmud.IrregularQuestionPattern
open Catalog

def test (v w : Person) (a b c d e f : Prop) := v=«rav-yosef-bar-minyumi» ∧ w=«rav-nachman-b-yaakov» ∧ (¬a ∧ b ∧ c ∧ ¬d ∧ ¬e ∧ f)

theorem criterion (a b c d e f : Prop) (h : test «rav-yosef-bar-minyumi» «rav-nachman-b-yaakov» a b c d e f) :
    ¬(a ↔ b) ∧ (b ↔ c) ∧ ¬(c ↔ d) := by
  simp [test,«rav-yosef-bar-minyumi»,«rav-nachman-b-yaakov»] at * <;> grind

theorem boundary (a b c d e f : Prop) (h : test «rav-yosef-bar-minyumi» «rav-nachman-b-yaakov» a b c d e f) :
    (a ↔ d) ∧ ¬(b ↔ e) ∧ (c ↔ f) := by
  simp [test,«rav-yosef-bar-minyumi»,«rav-nachman-b-yaakov»] at * <;> grind

end Talmud.IrregularQuestionPattern
