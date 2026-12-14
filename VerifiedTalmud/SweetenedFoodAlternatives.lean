import VerifiedTalmud.Catalog

/-!
SOURCE: Yoma 83b:10. Rav Huna son of Rav Yehoshua and Rav Pappa extend a reported list of foods.
MODEL: Compare the additional listed combinations only. Flags indicate presence of honey, fine wheat flour and barley flour. This is a historical classification with no assertion of efficacy.
-/
namespace Talmud.SweetenedFoodAlternatives
open Catalog

def test (v : Person) (h f b : Prop) := h ∧ (v=«rav-huna-b-r-yehoshua» ∧ f ∨ v=«rav-pappa» ∧ b)

theorem criterion (h f b : Prop) :
    (test «rav-huna-b-r-yehoshua» h f b ↔ test «rav-pappa» h f b) ↔ ¬h ∨ (f ↔ b) := by
  simp [test,«rav-huna-b-r-yehoshua»,«rav-pappa»] at * <;> grind

theorem boundary (h f b : Prop) (q : test «rav-huna-b-r-yehoshua» h f b) (r : ¬test «rav-pappa» h f b) :
    test «rav-pappa» h b f ∧ ¬test «rav-huna-b-r-yehoshua» h b f ∧ ¬test «rav-pappa» False b f := by
  simp [test,«rav-huna-b-r-yehoshua»,«rav-pappa»] at * <;> grind

end Talmud.SweetenedFoodAlternatives
