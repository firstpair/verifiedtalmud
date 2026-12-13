import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Nazir 6:9:3. Rabbi Yoḥanan’s denial of tasting food after eating ḥalita is contrasted with Rabbi Yoshiah’s biblical usage for vows.
MODEL: Compare the ordinary denial to the broader vow test on this dish, other shared foods and water or salt. Liquids here refer only to water.
-/
namespace Talmud.BiblicalFoodScope
open Catalog

def test (v : Person) (dish shared _exempt : Prop) := v=«rabbi-yochanan-b-napacha» ∧ ¬shared ∨ v=«rabbi-yoshiah» ∧ ¬dish ∧ ¬shared

theorem criterion (d s e : Prop) :
    test «rabbi-yochanan-b-napacha» d s e ∧ ¬test «rabbi-yoshiah» d s e ↔ d ∧ ¬s := by
  simp [test,«rabbi-yochanan-b-napacha»,«rabbi-yoshiah»] at * <;> grind

theorem boundary (d s : Prop) :
    (∀ e : Prop, test «rabbi-yochanan-b-napacha» d s e ↔ test «rabbi-yoshiah» d s e) ↔ (d → s) := by
  constructor
  · intro h
    have k := h False
    simp [test,«rabbi-yochanan-b-napacha»,«rabbi-yoshiah»] at k <;> grind
  · intro h e
    simp [test,«rabbi-yochanan-b-napacha»,«rabbi-yoshiah»] <;> grind

end Talmud.BiblicalFoodScope
