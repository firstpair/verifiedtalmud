import VerifiedTalmud.Catalog

/-!
SOURCE: Berakhot 42b:6-7. Rav Nahman and Rav Sheshet differ on extending the wine blessing during the meal to wine after it.
MODEL: Count only a new blessing for after-meal wine. Flag m marks wine already blessed during the meal, a marks wine served afterward. Exclude a premeal blessing.
-/
namespace Talmud.MealWineExemption
open Catalog

def test (v : Person) (m a b : Prop) := v=«rav-nachman-b-yaakov» ∧ (b ↔ a ∧ ¬m) ∨ v=«rav-sheshet» ∧ (b ↔ a)

theorem criterion (m a b : Prop) (q : test «rav-nachman-b-yaakov» m a b) :
    ¬test «rav-sheshet» m a b ↔ m ∧ a := by
  simp [test,«rav-nachman-b-yaakov»,«rav-sheshet»] at * <;> grind

theorem boundary (a b : Prop) (q : test «rav-nachman-b-yaakov» False a b) :
    test «rav-sheshet» True a b ∧ (test «rav-nachman-b-yaakov» True a b ↔ ¬a) := by
  simp [test,«rav-nachman-b-yaakov»,«rav-sheshet»] at * <;> grind

end Talmud.MealWineExemption
