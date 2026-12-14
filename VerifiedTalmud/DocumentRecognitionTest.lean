import VerifiedTalmud.Catalog

/-!
SOURCE: Gittin 64b:7-8. The proposed substitution reading of Rabbi Yohanan is challenged by a distinction test transmitted from Rav Aha son of Rav Ika.
MODEL: Represent the first by keeping the other object in mistake, the second by correctly distinguishing the document. Assume a current mistake excludes recognition.
-/
namespace Talmud.DocumentRecognitionTest
open Catalog

def test (v : Person) (m d : Prop) := ¬(m ∧ d) ∧ (v=«rabbi-yochanan-b-napacha» ∧ m ∨ v=«rav-aha-b-rav-iqa» ∧ d)

theorem criterion (m d : Prop) (q : test «rabbi-yochanan-b-napacha» m d) :
    ¬test «rav-aha-b-rav-iqa» m d ∧ test «rav-aha-b-rav-iqa» d m := by
  simp [test,«rabbi-yochanan-b-napacha»,«rav-aha-b-rav-iqa»] at * <;> grind

theorem boundary (m d : Prop) (q : ¬(m ∧ d)) :
    ¬test «rabbi-yochanan-b-napacha» m d ∧ ¬test «rav-aha-b-rav-iqa» m d ↔ ¬m ∧ ¬d := by
  simp [test,«rabbi-yochanan-b-napacha»,«rav-aha-b-rav-iqa»] at * <;> grind

end Talmud.DocumentRecognitionTest
