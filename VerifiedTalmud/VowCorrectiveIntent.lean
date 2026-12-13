import VerifiedTalmud.Catalog

/-!
SOURCE: Menachot 103a:7-10. Rabbi Yohanan reconciles the meal-offering rule with Hillel’s school through evidence of a corrected intention.
MODEL: Compare the initial-phrase explanation to the informed correction in a contradictory vow. Keep the separate challenge from barley and lentils as a test of ignoring the last phrase.
-/
namespace Talmud.VowCorrectiveIntent
open Catalog

def test (v : Person) (b i c : Prop) := v=«rabbi-yochanan-b-napacha» ∧ (i ∧ (b → c))

theorem criterion (i c : Prop) :
    test «rabbi-yochanan-b-napacha» False i c ∧ ¬test «rabbi-yochanan-b-napacha» True i c ↔ i ∧ ¬c := by
  simp [test] at * <;> grind

theorem boundary (i x y : Prop) :
    (test «rabbi-yochanan-b-napacha» True i x ↔ test «rabbi-yochanan-b-napacha» True i y) ↔ ¬i ∨ (x ↔ y) := by
  simp [test] at * <;> grind

end Talmud.VowCorrectiveIntent
