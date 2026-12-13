import VerifiedTalmud.Catalog

/-!
SOURCE: Chullin 91a:11. Yehuda requires an olive bulk in the contrast with liability for a whole item below that size.
MODEL: Compare only the quantity condition and the competing whole-item exception using positive integral measures.
-/
namespace Talmud.WholeNerveMinimum
open Catalog

def test (v : Person) (exception whole : Prop) (size olive : Nat) := v=«rabbi-yehudah-b-ilai» ∧ 0<size ∧ (olive≤size ∨ exception ∧ whole)

theorem criterion (w : Prop) (s o : Nat) :
    test «rabbi-yehudah-b-ilai» True w s o ∧ ¬test «rabbi-yehudah-b-ilai» False w s o ↔ w ∧ 0<s ∧ s<o := by
  simp [test] at * <;> grind

theorem boundary (s o : Nat) (_h : 0<o) :
    test «rabbi-yehudah-b-ilai» False True (s+1) o ∧ ¬test «rabbi-yehudah-b-ilai» False True s o ↔ s+1=o := by
  simp [test] at * <;> grind

end Talmud.WholeNerveMinimum
