import VerifiedTalmud.Catalog

/-!
SOURCE: Eruvin 23a:11-15. The objections compare the intervening comments between Rabbi Yehuda’s rulings with those between Rabbi Eliezer’s.
MODEL: Test whether an interruption blocks the connective meaning furthermore. Compare a blanket interruption rule and the refined rule requiring a change of subject. Model the examples without attributing this editorial principle to either sage.
-/
namespace Talmud.InterruptedFurtherRuling
open Catalog

def test (v : Person) (i d : Prop) := v=«rabbi-yehudah-b-ilai» ∧ i ∧ d ∨ v=«rabbi-eliezer-b-hyrcanus» ∧ i ∧ ¬d

theorem criterion (i d : Prop) :
    (test «rabbi-yehudah-b-ilai» i d ∨ test «rabbi-eliezer-b-hyrcanus» i d) ∧ ¬(test «rabbi-yehudah-b-ilai» i d ∧ test «rabbi-eliezer-b-hyrcanus» i d) ↔ i := by
  simp [test,«rabbi-yehudah-b-ilai»,«rabbi-eliezer-b-hyrcanus»] at * <;> grind

theorem boundary (i d : Prop) :
    i ∧ ¬test «rabbi-yehudah-b-ilai» i d ↔ test «rabbi-eliezer-b-hyrcanus» i d := by
  simp [test,«rabbi-yehudah-b-ilai»,«rabbi-eliezer-b-hyrcanus»] at * <;> grind

end Talmud.InterruptedFurtherRuling
