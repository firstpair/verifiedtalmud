import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Berakhot 6:1:1. Rabbi Yehuda separates vegetables from ordinary produce of the ground.
MODEL: For ground produce only, compare eligibility for the standard soil formula under his reading with the opening rule. Bread takes priority over the vegetable flag.
-/
namespace Talmud.VegetableFormulaException
open Catalog

def test (v : Person) (b g : Prop) := v=«rabbi-yehudah-b-ilai» ∧ (¬b ∧ ¬g)

theorem criterion (b g : Prop) :
    ¬b ∧ ¬test «rabbi-yehudah-b-ilai» b g ↔ g ∧ ¬b := by
  simp [test] at * <;> grind

theorem boundary (b g : Prop) :
    (test «rabbi-yehudah-b-ilai» b g ↔ test «rabbi-yehudah-b-ilai» b (¬g)) ↔ b := by
  simp [test] at * <;> grind

end Talmud.VegetableFormulaException
