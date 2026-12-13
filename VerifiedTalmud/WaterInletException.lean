import VerifiedTalmud.Catalog

/-!
SOURCE: Eruvin 12a:14-16. Rav Yosef adduces one board for the inlet, but Abaye cites a special leniency for water.
MODEL: Contrast one board throughout with a two-board requirement outside the exception.
-/
namespace Talmud.WaterInletException
open Catalog

def test (v : Person) (w : Prop) (n : Nat) := v=«rav-yosef-b-chiyya» ∧ 1≤n ∨ v=«abaye» ∧ (2≤n ∨ w ∧ 1≤n)

theorem criterion (w : Prop) (n : Nat) :
    test «rav-yosef-b-chiyya» w n ∧ ¬test «abaye» w n ↔ ¬w ∧ n=1 := by
  simp [test,«rav-yosef-b-chiyya»,«abaye»] at * <;> grind

theorem boundary (n : Nat) :
    (test «rav-yosef-b-chiyya» True n ↔ test «abaye» True n) ∧ (test «abaye» True n ∧ ¬test «abaye» False n ↔ n=1) := by
  simp [test,«rav-yosef-b-chiyya»,«abaye»] at * <;> grind

end Talmud.WaterInletException
