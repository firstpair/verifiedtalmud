import VerifiedTalmud.Catalog

/-!
SOURCE: Shabbat 137b:14. Rabbi Yoḥanan reports consensus on a first temporary shelter and disagreement on extensions on either day.
MODEL: Contrast Rabbi Eliezer’s rejection with the Sages’ permission only within this case.
-/
namespace Talmud.TemporaryExtensions
open Catalog

def test (v : Person) (extension sages : Prop) := v=«rabbi-yochanan-b-napacha» ∧ extension ∧ sages

theorem diagnostic (e : Prop) :
    ¬(test «rabbi-yochanan-b-napacha» e True ↔ test «rabbi-yochanan-b-napacha» e False) ↔ e := by
  simp [test] at * <;> grind

theorem sequence (a b : Prop) :
    (test «rabbi-yochanan-b-napacha» a True ∧ test «rabbi-yochanan-b-napacha» b True) ↔ ¬(test «rabbi-yochanan-b-napacha» (¬a) True ∨ test «rabbi-yochanan-b-napacha» (¬b) True) := by
  simp [test] at * <;> grind

end Talmud.TemporaryExtensions
