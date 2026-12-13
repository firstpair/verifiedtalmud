import VerifiedTalmud.Catalog

/-!
SOURCE: Sanhedrin 98b:15. Rav gives Rabbi and Daniel as separate examples depending on the living or departed alternative.
MODEL: Test whether a proposed example matches its branch. Assume the alternatives are exclusive. Do not identify either figure as the Messiah.
-/
namespace Talmud.LivingDepartedExamples
open Catalog

def test (v w : Person) (l : Prop) := v=«rav» ∧ ((l ∧ w=«rabi») ∨ (¬l ∧ w=«daniel»))

theorem criterion (l : Prop) :
    (test «rav» «rabi» l ∨ test «rav» «daniel» l) ∧ ¬(test «rav» «rabi» l ∧ test «rav» «daniel» l) := by
  simp [test,«rav»,«rabi»,«daniel»] at * <;> grind

theorem boundary (l : Prop) (x : Person) (q : test «rav» x l) :
    ¬test «rav» x (¬l) ∧ (x=«daniel» ↔ ¬l) := by
  simp [test,«rav»,«rabi»,«daniel»] at * <;> grind

end Talmud.LivingDepartedExamples
