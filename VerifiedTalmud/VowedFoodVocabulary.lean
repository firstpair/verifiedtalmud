import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Eruvin 3:1:8. Rabbi Yoshiah’s scriptural standard is invoked against Rabbi Yohanan’s everyday language after eating.
MODEL: Compare an item called food in Scripture with its treatment in the speaker’s ordinary language. Do not infer an actual vow.
-/
namespace Talmud.VowedFoodVocabulary
open Catalog

def test (v : Person) (b c o : Prop) := o ∧ (v=«rabbi-yoshiah» ∧ b ∨ v=«rabbi-yochanan-b-napacha» ∧ c)

theorem criterion (b c o : Prop) :
    test «rabbi-yoshiah» b c o ∧ ¬test «rabbi-yochanan-b-napacha» b c o ↔ o ∧ b ∧ ¬c := by
  simp [test,«rabbi-yoshiah»,«rabbi-yochanan-b-napacha»] at * <;> grind

theorem boundary (b c : Prop) :
    (test «rabbi-yoshiah» b c True ↔ test «rabbi-yochanan-b-napacha» b c True) ↔ (b ↔ c) := by
  simp [test,«rabbi-yoshiah»,«rabbi-yochanan-b-napacha»] at * <;> grind

end Talmud.VowedFoodVocabulary
