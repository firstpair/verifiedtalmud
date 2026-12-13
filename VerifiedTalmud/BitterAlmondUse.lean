import VerifiedTalmud.Catalog

/-!
SOURCE: Eruvin 28b:11-12. Rabbi Yohanan answers the objection about mature bitter almonds through potential sweetening.
MODEL: Extend the opening ripeness test by allowing cookable mature bitter almonds as a food case. No choice between variant reports.
-/
namespace Talmud.BitterAlmondUse
open Catalog

def test (v : Person) (b l c : Prop) := v=«rabbi-yochanan-b-napacha» ∧ ((b ∧ ¬l) ∨ (¬b ∧ l) ∨ (b ∧ l ∧ c))

theorem criterion (b l : Prop) :
    test «rabbi-yochanan-b-napacha» b l True ∧ ¬test «rabbi-yochanan-b-napacha» b l False ↔ b ∧ l := by
  simp [test] at * <;> grind

theorem boundary (b c : Prop) :
    (test «rabbi-yochanan-b-napacha» b True c ↔ test «rabbi-yochanan-b-napacha» b False c) ↔ b ∧ c := by
  simp [test] at * <;> grind

end Talmud.BitterAlmondUse
