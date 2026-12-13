import VerifiedTalmud.Catalog

/-!
SOURCE: Shabbat 133b:12-13. Rav Pappa raises the possibility of divided responsibility and Rav Ashi describes the particular deadline failure.
MODEL: Assume a common remaining time and serial tasks. Compare the case for a handoff with the insufficiency of the full interval. Do not model the procedure.
-/
namespace Talmud.DeadlineAndHandoff
open Catalog

def test (v : Person) (x y t : Nat) := v=«rav-pappa» ∧ x+y≤t ∨ v=«rav-ashi» ∧ t<x+y

theorem criterion (x y t : Nat) (q : x≤t) :
    test «rav-ashi» x y t ↔ t-x<y := by
  simp [test,«rav-pappa»,«rav-ashi»] at * <;> grind

theorem boundary (x y t k : Nat) (_h : test «rav-ashi» x y t) :
    test «rav-pappa» x y (t+k) ↔ x+y-t≤k := by
  simp [test,«rav-pappa»,«rav-ashi»] at * <;> grind

end Talmud.DeadlineAndHandoff
