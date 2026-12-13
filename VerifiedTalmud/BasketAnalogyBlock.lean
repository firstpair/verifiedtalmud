import VerifiedTalmud.Catalog

/-!
SOURCE: Chullin 14b:13-14. Rav’s account of Rabbi Yehuda’s dissent even on olive and grape baskets undermines the analogy.
MODEL: Test an inference requiring both the shared usual designation and agreement in the source case. Dissent is enough to block that inference without settling the animal case by itself.
-/
namespace Talmud.BasketAnalogyBlock
open Catalog

def test (v w : Person) (d s a : Prop) := v=«rav» ∧ w=«rabbi-yehudah-b-ilai» ∧ (¬s ∧ (a → d ∧ s))

theorem criterion (d s a : Prop) (h : test «rav» «rabbi-yehudah-b-ilai» d s a) :
    ¬a ∧ test «rav» «rabbi-yehudah-b-ilai» (¬d) s a := by
  simp [test,«rav»,«rabbi-yehudah-b-ilai»] at * <;> grind

theorem boundary (d s a : Prop) (h : test «rav» «rabbi-yehudah-b-ilai» d s a) :
    (d ∧ s ↔ d ∧ True) ↔ ¬d := by
  simp [test,«rav»,«rabbi-yehudah-b-ilai»] at * <;> grind

end Talmud.BasketAnalogyBlock
