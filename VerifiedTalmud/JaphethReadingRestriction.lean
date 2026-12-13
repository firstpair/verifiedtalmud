import VerifiedTalmud.Catalog

/-!
SOURCE: Megillah 9b:4-5. Rabbi Yohanan invokes Japheth and Rabbi Hiyya bar Abba answers the objection about other descendants by a beauty criterion.
MODEL: Contrast the first phrase taken alone with the response among possible additional languages, without extending the permission.
-/
namespace Talmud.JaphethReadingRestriction
open Catalog

def test (v : Person) (j b : Prop) := v=«rabbi-yochanan-b-napacha» ∧ j ∨ v=«rabbi-chiyya-b-abba» ∧ j ∧ b

theorem criterion (j b : Prop) :
    test «rabbi-yochanan-b-napacha» j b ∧ ¬test «rabbi-chiyya-b-abba» j b ↔ j ∧ ¬b := by
  simp [test,«rabbi-yochanan-b-napacha»,«rabbi-chiyya-b-abba»] at * <;> grind

theorem boundary (j b : Prop) :
    (test «rabbi-yochanan-b-napacha» j b ↔ test «rabbi-chiyya-b-abba» j b) ∧ test «rabbi-yochanan-b-napacha» j b ↔ j ∧ b := by
  simp [test,«rabbi-yochanan-b-napacha»,«rabbi-chiyya-b-abba»] at * <;> grind

end Talmud.JaphethReadingRestriction
