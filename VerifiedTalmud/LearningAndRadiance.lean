import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Pesachim 10:1:13. Rabbi Yohanan offers learning as another explanation of Rabbi Abbahu’s radiant face.
MODEL: Test the students’ inference in a deliberately narrow two-cause model where either treasure or learning suffices and both may coexist. Take the answer about the old tradition as learning.
-/
namespace Talmud.LearningAndRadiance
open Catalog

def test (v w : Person) (r t l : Prop) := v=«rabbi-yochanan-b-napacha» ∧ w=«rabbi-abahu» ∧ (r ↔ t ∨ l)

theorem criterion (t l : Prop) :
    (test «rabbi-yochanan-b-napacha» «rabbi-abahu» True t l ∧ ¬t) ↔ l ∧ ¬t := by
  simp [test,«rabbi-yochanan-b-napacha»,«rabbi-abahu»] at * <;> grind

theorem boundary (r l : Prop) :
    (test «rabbi-yochanan-b-napacha» «rabbi-abahu» r False l ∧ test «rabbi-yochanan-b-napacha» «rabbi-abahu» r True l) ↔ r ∧ l := by
  simp [test,«rabbi-yochanan-b-napacha»,«rabbi-abahu»] at * <;> grind

end Talmud.LearningAndRadiance
