import VerifiedTalmud.Catalog

/-!
SOURCE: Beitzah 22a:11-12. Rabbah distinguishes danger from property loss and assigns the smoke exception to Rabbi Yehuda.
MODEL: Model the two questions together only for comparing the stated grounds. No practical guidance.
-/
namespace Talmud.FestivalLossDistinction
open Catalog

def test (v : Person) (d s : Prop) := v=«rabbah-b-nachmani» ∧ d ∨ v=«rabbi-yehudah-b-ilai» ∧ (d ∨ s)

theorem criterion (d s : Prop) :
    test «rabbi-yehudah-b-ilai» d s ∧ ¬test «rabbah-b-nachmani» d s ↔ ¬d ∧ s := by
  simp [test,«rabbah-b-nachmani»,«rabbi-yehudah-b-ilai»] at * <;> grind

theorem boundary (d s : Prop) :
    (test «rabbah-b-nachmani» d s ↔ test «rabbi-yehudah-b-ilai» d s) ∧ (test «rabbah-b-nachmani» d (¬s) ↔ test «rabbi-yehudah-b-ilai» d (¬s)) ↔ d := by
  simp [test,«rabbah-b-nachmani»,«rabbi-yehudah-b-ilai»] at * <;> grind

end Talmud.FestivalLossDistinction
