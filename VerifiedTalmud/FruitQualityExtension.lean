import VerifiedTalmud.Catalog

/-!
SOURCE: Sotah 48a:14. Rabbi Yose adds loss of richness to Rabbi Yehoshua’s account of lost flavor and dew without blessing.
MODEL: Compare what would satisfy the two descriptions with the daily affliction held fixed. Silence on richness in the earlier testimony is not denial.
-/
namespace Talmud.FruitQualityExtension
open Catalog

def test (v : Person) (d t r : Prop) := d ∧ t ∧ (v=«rabbi-yehoshua-b-hananyah» ∨ v=«rabbi-yose-b-chalafta» ∧ r)

theorem criterion (d t r : Prop) :
    test «rabbi-yehoshua-b-hananyah» d t r ∧ ¬test «rabbi-yose-b-chalafta» d t r ↔ d ∧ t ∧ ¬r := by
  simp [test,«rabbi-yehoshua-b-hananyah»,«rabbi-yose-b-chalafta»] at * <;> grind

theorem boundary (d t r : Prop) :
    test «rabbi-yose-b-chalafta» d t r ∨ test «rabbi-yose-b-chalafta» d t (¬r) ↔ test «rabbi-yehoshua-b-hananyah» d t r := by
  simp [test,«rabbi-yehoshua-b-hananyah»,«rabbi-yose-b-chalafta»] at * <;> grind

end Talmud.FruitQualityExtension
