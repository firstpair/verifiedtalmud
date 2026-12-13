import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Batra 10a:16. Rabbi Hiyya bar Abba transmits Rabbi Yohanan’s differentiation of two charity verses.
MODEL: Use a flag for judgment rather than unusual death for each of the two verses in citation order. They address different consequences, and the wrath parallel selects judgment for the first when accepted.
-/
namespace Talmud.WrathVerseAssignment
open Catalog

def test (v w : Person) (a b k : Prop) := v=«rabbi-chiyya-b-abba» ∧ w=«rabbi-yochanan-b-napacha» ∧ (¬(a ↔ b) ∧ (k → a))

theorem criterion (a b : Prop) :
    test «rabbi-chiyya-b-abba» «rabbi-yochanan-b-napacha» a b True ↔ a ∧ ¬b := by
  simp [test,«rabbi-chiyya-b-abba»,«rabbi-yochanan-b-napacha»] at * <;> grind

theorem boundary (a b k : Prop) (h : test «rabbi-chiyya-b-abba» «rabbi-yochanan-b-napacha» a b k) :
    test «rabbi-chiyya-b-abba» «rabbi-yochanan-b-napacha» b a k ↔ ¬k := by
  simp [test,«rabbi-chiyya-b-abba»,«rabbi-yochanan-b-napacha»] at * <;> grind

end Talmud.WrathVerseAssignment
