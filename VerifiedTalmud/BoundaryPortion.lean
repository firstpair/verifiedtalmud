import VerifiedTalmud.Catalog

/-!
SOURCE: Pesachim 84b:8-9. Rav Pappa distinguishes overall fitness from edibility of a particular portion and cites Rabbi Yishmael son of Rabbi Yoḥanan ben Beroka.
MODEL: Compare the overall test in Rav Pappa’s explanation with the local test in the cited baraita. Do not assign him a personal verdict.
-/
namespace Talmud.BoundaryPortion
open Catalog

def test (v : Person) (whole portion : Prop) := whole ∧ (v=«rav-pappa» ∨ portion)

theorem dispute (w p : Prop) :
    test «rav-pappa» w p ∧ ¬test «rabbi-yishmael-b-yohanan-b-berokah» w p ↔ w ∧ ¬p := by
  simp [test,«rav-pappa»,«rabbi-yishmael-b-yohanan-b-berokah»] at * <;> grind

theorem recover (w : Prop) :
    (test «rabbi-yishmael-b-yohanan-b-berokah» w True ↔ test «rabbi-yishmael-b-yohanan-b-berokah» w False) ↔ ¬w := by
  simp [test,«rav-pappa»,«rabbi-yishmael-b-yohanan-b-berokah»] at * <;> grind

end Talmud.BoundaryPortion
