import VerifiedTalmud.Catalog

/-!
SOURCE: Shabbat 121b:4. Rav Yosef invokes a five-category teaching against Rabbi Yehoshua ben Levi’s general statement about harmful creatures.
MODEL: Compare coverage of a general class with a proposed exhaustive list. The geography and species restrictions are represented by a single membership test. The challenge is provisional.
-/
namespace Talmud.FiveExceptionsChallenge
open Catalog

def test (v : Person) (h l : Prop) := h ∧ (v=«rabbi-yehoshua-b-levi» ∨ v=«rav-yosef-b-chiyya» ∧ l)

theorem criterion (h l : Prop) :
    test «rabbi-yehoshua-b-levi» h l ∧ ¬test «rav-yosef-b-chiyya» h l ↔ h ∧ ¬l := by
  simp [test,«rabbi-yehoshua-b-levi»,«rav-yosef-b-chiyya»] at * <;> grind

theorem boundary (h l : Prop) :
    (test «rabbi-yehoshua-b-levi» h l ↔ test «rav-yosef-b-chiyya» h l) ↔ (h → l) := by
  simp [test,«rabbi-yehoshua-b-levi»,«rav-yosef-b-chiyya»] at * <;> grind

end Talmud.FiveExceptionsChallenge
