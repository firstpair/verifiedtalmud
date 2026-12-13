import VerifiedTalmud.Catalog

/-!
SOURCE: Gittin 74a:21. Rabbi Zeira contrasts his earlier understanding with the consensus reported in Rabbi Yohanan’s name.
MODEL: Take Rabbi’s immediate reading as fixed. The first flag records whether the Sages also read the condition immediately and the second whether there is a dispute over today and after death. The earlier report is silent about the latter.
-/
namespace Talmud.ConditionalFormulaConsensus
open Catalog

def test (v : Person) (a d : Prop) := v=«rav-zera» ∧ ¬a ∨ v=«rabbi-yochanan-b-napacha» ∧ a ∧ d

theorem criterion (a d : Prop) :
    (test «rav-zera» a d ∨ test «rabbi-yochanan-b-napacha» a d) ↔ (a → d) := by
  simp [test,«rav-zera»,«rabbi-yochanan-b-napacha»] at * <;> grind

theorem boundary (d : Prop) :
    (∃ a : Prop, test «rav-zera» a d ∧ test «rabbi-yochanan-b-napacha» (¬a) d) ↔ d := by
  constructor
  · rintro ⟨z,h⟩
    simp [test,«rav-zera»,«rabbi-yochanan-b-napacha»] at * <;> grind
  · intro h
    refine ⟨False,?_⟩
    simp [test,«rav-zera»,«rabbi-yochanan-b-napacha»] at * <;> grind

end Talmud.ConditionalFormulaConsensus
