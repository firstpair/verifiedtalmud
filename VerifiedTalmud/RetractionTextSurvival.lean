import VerifiedTalmud.Catalog

/-!
SOURCE: Chullin 32b:11. Rabbi Hiyya bar Abba transmits Rabbi Yohanan’s explanation by a retraction with the old wording retained.
MODEL: Treat earlier and later rulings as distinct. Compare their dates of formulation with the change, without dating the final compilation.
-/
namespace Talmud.RetractionTextSurvival
open Catalog

def test (v w : Person) (x r y : Nat) := v=«rabbi-chiyya-b-abba» ∧ w=«rabbi-yochanan-b-napacha» ∧ (x<r ∧ r≤y)

theorem criterion (x r y : Nat) (q : test «rabbi-chiyya-b-abba» «rabbi-yochanan-b-napacha» x r y) :
    x<y ∧ ¬test «rabbi-chiyya-b-abba» «rabbi-yochanan-b-napacha» y r x := by
  simp [test,«rabbi-chiyya-b-abba»,«rabbi-yochanan-b-napacha»] at * <;> grind

theorem boundary (x r y : Nat) (q : test «rabbi-chiyya-b-abba» «rabbi-yochanan-b-napacha» x r y) :
    (¬test «rabbi-chiyya-b-abba» «rabbi-yochanan-b-napacha» x (r+1) y ∧ ¬test «rabbi-chiyya-b-abba» «rabbi-yochanan-b-napacha» x (r-1) y) ↔ y=x+1 := by
  simp [test,«rabbi-chiyya-b-abba»,«rabbi-yochanan-b-napacha»] at * <;> grind

end Talmud.RetractionTextSurvival
