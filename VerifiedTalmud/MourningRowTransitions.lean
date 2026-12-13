import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Sanhedrin 2:2:6. Rabbi Yehuda distinguishes purpose in the row from visibility at the eulogy.
MODEL: Use h for presence from honor and l for seeing the inner gathering. Compare obligation in the two settings.
-/
namespace Talmud.MourningRowTransitions
open Catalog

def test (v : Person) (r h l : Prop) := v=«rabbi-yehudah-b-ilai» ∧ ((r ∧ h) ∨ (¬r ∧ ¬l))

theorem criterion (h l : Prop) :
    (test «rabbi-yehudah-b-ilai» True h l ↔ test «rabbi-yehudah-b-ilai» False h l) ↔ (h ↔ ¬l) := by
  simp [test] at * <;> grind

theorem boundary (r h l : Prop) :
    test «rabbi-yehudah-b-ilai» r h l ↔ ¬test «rabbi-yehudah-b-ilai» (¬r) l h := by
  simp [test] at * <;> grind

end Talmud.MourningRowTransitions
