import VerifiedTalmud.Catalog

/-!
SOURCE: Pesachim 53b:13. Rabbi Shimon ben Elazar invokes Sabbath honor and Rabbi Yohanan supplies the Sages’ opposing prohibition.
MODEL: Limit the comparison to a place with the custom against kindling on Yom Kippur. Let s denote concurrence with Sabbath, e acceptance of the override and l a decision to light. Rabbi Yohanan reports the contrary view.
-/
namespace Talmud.YomKippurLampOverride
open Catalog

def test (v w : Person) (s e l : Prop) := v=«rabbi-shimon-b-elazar» ∧ w=«rabbi-yochanan-b-napacha» ∧ (l ↔ s ∧ e)

theorem criterion (s l : Prop) :
    test «rabbi-shimon-b-elazar» «rabbi-yochanan-b-napacha» s True l ∧ ¬test «rabbi-shimon-b-elazar» «rabbi-yochanan-b-napacha» s False l ↔ s ∧ l := by
  simp [test,«rabbi-shimon-b-elazar»,«rabbi-yochanan-b-napacha»] at * <;> grind

theorem boundary (s e : Prop) :
    test «rabbi-shimon-b-elazar» «rabbi-yochanan-b-napacha» s e False ↔ ¬s ∨ ¬e := by
  simp [test,«rabbi-shimon-b-elazar»,«rabbi-yochanan-b-napacha»] at * <;> grind

end Talmud.YomKippurLampOverride
