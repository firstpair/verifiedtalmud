import VerifiedTalmud.Catalog

/-!
SOURCE: Nazir 46b:6. Rav’s alternate report encounters the obviousness objection under Rabbi Eliezer and a contrary inference under the Sages.
MODEL: Test a requirement to complete all rites versus a proposed inference that nonessential shaving also removes the waving requirement. Leave the continuation open.
-/
namespace Talmud.WavingRequirementPuzzle
open Catalog

def test (v w : Person) (a s i : Prop) := v=«rav» ∧ w=«rabbi-eliezer-b-hyrcanus» ∧ ((a → s) ∧ (i ∧ ¬s → False))

theorem criterion (a i : Prop) :
    test «rav» «rabbi-eliezer-b-hyrcanus» a True i ∧ ¬test «rav» «rabbi-eliezer-b-hyrcanus» a False i ↔ a ∨ i := by
  simp [test,«rav»,«rabbi-eliezer-b-hyrcanus»] at * <;> grind

theorem boundary (a s : Prop) :
    test «rav» «rabbi-eliezer-b-hyrcanus» a s False ∧ ¬test «rav» «rabbi-eliezer-b-hyrcanus» a s True ↔ ¬a ∧ ¬s := by
  simp [test,«rav»,«rabbi-eliezer-b-hyrcanus»] at * <;> grind

end Talmud.WavingRequirementPuzzle
