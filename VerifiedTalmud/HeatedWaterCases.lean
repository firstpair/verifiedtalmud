import VerifiedTalmud.Catalog

/-!
SOURCE: Chullin 106a:6-7. Rabbi Yoḥanan allows washing with fire-heated water and Ḥizkiyya allows direct hand immersion at the springs.
MODEL: Restrict the comparison to fire-heated washing, spring washing and spring immersion of hands, without deciding later qualifications.
-/
namespace Talmud.HeatedWaterCases
open Catalog

def test (v : Person) (f i : Prop) := v=«rabbi-yochanan-b-napacha» ∧ f ∧ ¬i ∨ v=«hizkiyah-b-hiyya» ∧ ¬f ∧ i

theorem criterion (f i : Prop) :
    (test «rabbi-yochanan-b-napacha» f i ∨ test «hizkiyah-b-hiyya» f i) ↔ ((f ∨ i) ∧ ¬(f ∧ i)) := by
  simp [test,«rabbi-yochanan-b-napacha»,«hizkiyah-b-hiyya»] at * <;> grind

theorem boundary (f i : Prop) (h : ¬(f ∧ i)) :
    (test «rabbi-yochanan-b-napacha» f i ↔ test «hizkiyah-b-hiyya» f i) ↔ ¬f ∧ ¬i := by
  simp [test,«rabbi-yochanan-b-napacha»,«hizkiyah-b-hiyya»] at * <;> grind

end Talmud.HeatedWaterCases
