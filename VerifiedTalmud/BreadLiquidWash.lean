import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Berakhot 8:2:11. Rav Huna restricts washing to bread while Rabbi Hoshaya mentions foods involving liquid.
MODEL: Test the reported bread and liquid criteria separately. Do not infer whether Hoshaya also imposes a distinct general rule for bread.
-/
namespace Talmud.BreadLiquidWash
open Catalog

def test (v : Person) (b l : Prop) := v=«rav-huna» ∧ b ∨ v=«rabbi-oshaya» ∧ l

theorem criterion (b l : Prop) :
    ¬(test «rav-huna» b l ↔ test «rabbi-oshaya» b l) ↔ (b ↔ ¬l) := by
  simp [test,«rav-huna»,«rabbi-oshaya»] at * <;> grind

theorem boundary (b l : Prop) (h : test «rav-huna» b l ∨ test «rabbi-oshaya» b l) :
    ¬(test «rav-huna» b (¬l) ∨ test «rabbi-oshaya» b (¬l)) ↔ ¬b := by
  simp [test,«rav-huna»,«rabbi-oshaya»] at * <;> grind

end Talmud.BreadLiquidWash
