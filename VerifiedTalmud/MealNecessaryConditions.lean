import VerifiedTalmud.Catalog

/-!
SOURCE: Berakhot 44a:7. Rav requires salt and Rabbi Yohanan requires the stated liquid component.
MODEL: Model each as a necessary condition only.
-/
namespace Talmud.MealNecessaryConditions
open Catalog

def test (v : Person) (m s l : Prop) := v=«rav» ∧ (m → s) ∨ v=«rabbi-yochanan-b-napacha» ∧ (m → l)

theorem criterion (m s l : Prop) :
    test «rav» m s l ∧ test «rabbi-yochanan-b-napacha» m s l ↔ (¬s ∨ ¬l → ¬m) := by
  simp [test,«rav»,«rabbi-yochanan-b-napacha»] at * <;> grind

theorem boundary (s l : Prop) :
    test «rav» False s l ∧ test «rabbi-yochanan-b-napacha» False s l ∧ (test «rav» True s l ∧ test «rabbi-yochanan-b-napacha» True s l ↔ s ∧ l) := by
  simp [test,«rav»,«rabbi-yochanan-b-napacha»] at * <;> grind

end Talmud.MealNecessaryConditions
