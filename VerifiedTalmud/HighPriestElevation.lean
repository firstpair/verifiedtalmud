import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Sotah 7:6:1. Rabbi Yehuda cites Aaron’s raised hands against the exception for the High Priest.
MODEL: Test the proposed precedent in the Temple only. Distinguish raising hands from lifting them above the plate.
-/
namespace Talmud.HighPriestElevation
open Catalog

def test (v w : Person) (r p : Prop) := v=«rabbi-yehudah-b-ilai» ∧ w=«aaron» ∧ (r ∧ (r → p))

theorem criterion (r p : Prop) :
    test «rabbi-yehudah-b-ilai» «aaron» r p ↔ r ∧ p := by
  simp [test,«rabbi-yehudah-b-ilai»,«aaron»] at * <;> grind

theorem boundary (r : Prop) :
    ¬test «rabbi-yehudah-b-ilai» «aaron» r False ∧ (test «rabbi-yehudah-b-ilai» «aaron» r True ↔ r) := by
  simp [test,«rabbi-yehudah-b-ilai»,«aaron»] at * <;> grind

end Talmud.HighPriestElevation
