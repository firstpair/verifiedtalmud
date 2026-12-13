import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Terumot 3:1:2. Rabbi Yonah asks how far Rabbi Yohanan’s doubtful food classification extends.
MODEL: Separate uncertain food status from a second doubtful contact. Test the explanatory contrast with the loaf without ruling on other consequences.
-/
namespace Talmud.DoubtfulFoodReach
open Catalog

def test (v w : Person) (f c : Prop) := v=«rabbi-yochanan-b-napacha» ∧ w=«rabbi-yonah» ∧ ((f ∨ c) ∧ ¬(f ∧ c))

theorem criterion (f c : Prop) :
    test «rabbi-yochanan-b-napacha» «rabbi-yonah» f c ↔ (f ↔ ¬c) := by
  simp [test,«rabbi-yochanan-b-napacha»,«rabbi-yonah»] at * <;> grind

theorem boundary (f c : Prop) (_h : test «rabbi-yochanan-b-napacha» «rabbi-yonah» f c) :
    (¬test «rabbi-yochanan-b-napacha» «rabbi-yonah» True c ↔ c) ∧ (¬test «rabbi-yochanan-b-napacha» «rabbi-yonah» f True ↔ f) := by
  simp [test,«rabbi-yochanan-b-napacha»,«rabbi-yonah»] at * <;> grind

end Talmud.DoubtfulFoodReach
