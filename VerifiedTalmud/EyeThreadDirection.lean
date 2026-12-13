import VerifiedTalmud.Catalog

/-!
SOURCE: Bekhorot 38b:8-9. Rabbi Meir and Rabbi Yose evaluate opposite directions of a thread crossing between the white and black.
MODEL: Track white entering black and black entering white independently and isolate this defect alone.
-/
namespace Talmud.EyeThreadDirection
open Catalog

def test (v : Person) (a b : Prop) := (v=«rabbi-meir» ∧ (a ∨ b)) ∨ (v=«rabbi-yose-b-chalafta» ∧ a)

theorem criterion (a b : Prop) :
    test «rabbi-meir» a b ∧ ¬test «rabbi-yose-b-chalafta» a b ↔ b ∧ ¬a := by
  simp [test,«rabbi-meir»,«rabbi-yose-b-chalafta»] at * <;> grind

theorem boundary (a b : Prop) :
    (test «rabbi-yose-b-chalafta» a b ↔ test «rabbi-yose-b-chalafta» b a) ↔ (test «rabbi-meir» a b → a ∧ b) := by
  simp [test,«rabbi-meir»,«rabbi-yose-b-chalafta»] at * <;> grind

end Talmud.EyeThreadDirection
