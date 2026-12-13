import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Ketubot 6:1:3. Rabbi Yoḥanan calls for another rationale in the wife’s case and Rabbi Ḥaggai proposes avoidance of quarrels.
MODEL: Contrast a right based solely on redirecting labor with its extension by a special marital ground.
-/
namespace Talmud.MaritalFindException
open Catalog

def test (v : Person) (r w q : Prop) := v=«rabbi-yochanan-b-napacha» ∧ r ∨ v=«rabbi-haggai» ∧ (r ∨ w ∧ q)

theorem criterion (r w q : Prop) :
    test «rabbi-haggai» r w q ∧ ¬test «rabbi-yochanan-b-napacha» r w q ↔ ¬r ∧ w ∧ q := by
  simp [test,«rabbi-yochanan-b-napacha»,«rabbi-haggai»] at * <;> grind

theorem boundary (r w : Prop) :
    test «rabbi-haggai» r w True ∧ ¬test «rabbi-haggai» r w False ↔ ¬r ∧ w := by
  simp [test,«rabbi-yochanan-b-napacha»,«rabbi-haggai»] at * <;> grind

end Talmud.MaritalFindException
