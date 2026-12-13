import VerifiedTalmud.Catalog

/-!
SOURCE: Nazir 44a:1-3. Rabbi Yehuda accepts specified partial remains. Rav follows the answer requiring wholeness for the father.
MODEL: Restrict to the father and compare only wholeness against the passage’s qualifying alternatives. No fixed biological timetable.
-/
namespace Talmud.WholeRelative
open Catalog

def test (v : Person) (whole qualifyingPart : Prop) := whole ∨ (v=«rabbi-yehudah-b-ilai» ∧ qualifyingPart)

theorem gap (w p : Prop) :
    (test «rabbi-yehudah-b-ilai» w p ∧ ¬test «rav» w p) ↔ p ∧ ¬w := by
  simp [test,«rabbi-yehudah-b-ilai»,«rav»] at * <;> grind

theorem unknown (w : Prop) :
    (test «rabbi-yehudah-b-ilai» w True ↔ test «rabbi-yehudah-b-ilai» w False) ↔ test «rav» w False := by
  simp [test,«rabbi-yehudah-b-ilai»,«rav»] at * <;> grind

end Talmud.WholeRelative
