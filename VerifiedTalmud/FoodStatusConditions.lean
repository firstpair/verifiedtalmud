import VerifiedTalmud.Catalog

/-!
SOURCE: Chullin 121b:17-18. Rabbi Yohanan’s validity requirement is illustrated by Rav Shmuel bar Yitzhak’s inspection example.
MODEL: Hold other conditions fixed. Assume the two queried defects ordinarily invalidate. Compare satisfaction of the singled-out requirement with full compliance without deciding how broadly the clarification applies.
-/
namespace Talmud.FoodStatusConditions
open Catalog

def test (v : Person) (i p d : Prop) := i ∧ (v=«rabbi-shmuel-b-yitzhak» ∨ v=«rabbi-yochanan-b-napacha» ∧ ¬p ∧ ¬d)

theorem criterion (i p d : Prop) :
    test «rabbi-shmuel-b-yitzhak» i p d ∧ ¬test «rabbi-yochanan-b-napacha» i p d ↔ i ∧ (p ∨ d) := by
  simp [test,«rabbi-yochanan-b-napacha»,«rabbi-shmuel-b-yitzhak»] at * <;> grind

theorem boundary (i p d : Prop) (h : test «rabbi-shmuel-b-yitzhak» i p d) :
    test «rabbi-yochanan-b-napacha» i p d ↔ (test «rabbi-yochanan-b-napacha» i p False ∧ test «rabbi-yochanan-b-napacha» i False d) := by
  simp [test,«rabbi-yochanan-b-napacha»,«rabbi-shmuel-b-yitzhak»] at * <;> grind

end Talmud.FoodStatusConditions
