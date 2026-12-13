import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Gittin 5:3:10. Rabbi Abba and Rabbi Yoḥanan locate the enactment in different disputes over two oxen.
MODEL: Compare the ground of exemption in the ordinary finding and return cases, excluding the later eyewitness challenge to the number found.
-/
namespace Talmud.FinderDisputedReturn
open Catalog

def test (v : Person) (r f : Prop) := v=«rabbi-abba» ∧ ¬r ∧ f ∨ v=«rabbi-yochanan-b-napacha» ∧ r ∧ f

theorem criterion (r f : Prop) :
    (test «rabbi-abba» r f ∨ test «rabbi-yochanan-b-napacha» r f) ∧ ¬(test «rabbi-abba» r f ∧ test «rabbi-yochanan-b-napacha» r f) ↔ f := by
  simp [test,«rabbi-abba»,«rabbi-yochanan-b-napacha»] at * <;> grind

theorem boundary (r f : Prop) :
    test «rabbi-abba» r f ↔ test «rabbi-yochanan-b-napacha» (¬r) f := by
  simp [test,«rabbi-abba»,«rabbi-yochanan-b-napacha»] at * <;> grind

end Talmud.FinderDisputedReturn
