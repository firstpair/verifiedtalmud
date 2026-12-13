import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Challah 4:4:15-16. Rabbi Yohanan’s analogy to most holy things meets the movables objection and Rav Sheshet’s inheritance analogy.
MODEL: Compare the provisional unrestricted implication for dedicated property with the land-restricted implication. Let w be membership in the current watch and l indicate land. Test eligibility of a priest.
-/
namespace Talmud.WatchLandQualification
open Catalog

def test (v : Person) (l w : Prop) := v=«rabbi-yochanan-b-napacha» ∧ w ∨ v=«rav-sheshet» ∧ (l → w)

theorem criterion (l w : Prop) :
    test «rav-sheshet» l w ∧ ¬test «rabbi-yochanan-b-napacha» l w ↔ ¬l ∧ ¬w := by
  simp [test,«rabbi-yochanan-b-napacha»,«rav-sheshet»] at * <;> grind

theorem boundary (l : Prop) :
    (test «rabbi-yochanan-b-napacha» l True ↔ test «rav-sheshet» l True) ∧ ((test «rabbi-yochanan-b-napacha» l False ↔ test «rav-sheshet» l False) ↔ l) := by
  simp [test,«rabbi-yochanan-b-napacha»,«rav-sheshet»] at * <;> grind

end Talmud.WatchLandQualification
