import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Sotah 1:1:8. Rabbi Yoḥanan in Rabbi Shimon ben Yoḥai’s name distinguishes permission for seclusion from permission to reside together.
MODEL: Within the cited mother, daughter and sister cases take kin types as alternatives and test only these two grounds.
-/
namespace Talmud.SeclusionResidenceContrast
open Catalog

def test (v : Person) (m s r : Prop) := (v=«rabbi-yochanan-b-napacha» ∨ v=«shimon-bar-yochai») ∧ (m ∨ (s ∧ ¬r))

theorem criterion (m s : Prop) :
    test «rabbi-yochanan-b-napacha» m s False ∧ ¬test «shimon-bar-yochai» m s True ↔ s ∧ ¬m := by
  simp [test,«rabbi-yochanan-b-napacha»,«shimon-bar-yochai»] at * <;> grind

theorem boundary (m s : Prop) :
    test «rabbi-yochanan-b-napacha» m s True ∧ test «shimon-bar-yochai» m s False ↔ m := by
  simp [test,«rabbi-yochanan-b-napacha»,«shimon-bar-yochai»] at * <;> grind

end Talmud.SeclusionResidenceContrast
