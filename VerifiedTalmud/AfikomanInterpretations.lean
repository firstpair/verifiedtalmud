import VerifiedTalmud.Catalog

/-!
SOURCE: Pesachim 119b:8-10. Rav interprets the restriction as leaving one group for another while Rabbi Yohanan identifies foods including dates and nuts.
MODEL: Track only the two proposed meanings. Mark moving groups by g and eating the specified foods by f. Treat them as independent for comparing the definitions, without deciding other prohibitions.
-/
namespace Talmud.AfikomanInterpretations
open Catalog

def test (v : Person) (g f : Prop) := v=«rav» ∧ g ∨ v=«rabbi-yochanan-b-napacha» ∧ f

theorem criterion (g f : Prop) :
    (test «rav» g f ↔ test «rabbi-yochanan-b-napacha» g f) ↔ (g ↔ f) := by
  simp [test,«rav»,«rabbi-yochanan-b-napacha»] at * <;> grind

theorem boundary (g f : Prop) (q : test «rav» g f) (h : ¬test «rabbi-yochanan-b-napacha» g f) :
    test «rav» g True ∧ test «rabbi-yochanan-b-napacha» g True ∧ ¬test «rav» False f ∧ ¬test «rabbi-yochanan-b-napacha» False f := by
  simp [test,«rav»,«rabbi-yochanan-b-napacha»] at * <;> grind

end Talmud.AfikomanInterpretations
