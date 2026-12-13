import VerifiedTalmud.Catalog

/-!
SOURCE: Pesachim 52a:7. Abaye applies Rabbi Yehuda’s stricter view after returning produce home from a depleted area.
MODEL: Compare a current-place screen to a screen retaining the visited place’s depletion after a completed return.
-/
namespace Talmud.ReturnedProduceStringency
open Catalog

def test (v w : Person) (r h d : Prop) := v=«abaye» ∧ w=«rabbi-yehudah-b-ilai» ∧ (r ∧ (h ∨ d))

theorem criterion (r h d : Prop) :
    test «abaye» «rabbi-yehudah-b-ilai» r h d ∧ ¬test «abaye» «rabbi-yehudah-b-ilai» r h False ↔ r ∧ ¬h ∧ d := by
  simp [test,«abaye»,«rabbi-yehudah-b-ilai»] at * <;> grind

theorem boundary (r h d : Prop) (q : test «abaye» «rabbi-yehudah-b-ilai» r h d) (k : ¬h) :
    test «abaye» «rabbi-yehudah-b-ilai» r d h ∧ ¬test «abaye» «rabbi-yehudah-b-ilai» False d h := by
  simp [test,«abaye»,«rabbi-yehudah-b-ilai»] at * <;> grind

end Talmud.ReturnedProduceStringency
