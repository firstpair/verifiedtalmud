import VerifiedTalmud.Catalog

/-!
SOURCE: Pesachim 102a:8. Rabbi Yehuda interrupts the meal for sanctification. Rabbi Yose permits continuing until dark.
MODEL: Measure the disputed delay during a meal already underway. Zero is immediate interruption.
-/
namespace Talmud.MealInterruptionDelay
open Catalog

def test (v : Person) (remaining delay : Nat) := delay≤remaining ∧ (v=«rabbi-yose-b-chalafta» ∨ delay=0)

theorem gap (r d : Nat) :
    (test «rabbi-yose-b-chalafta» r d ∧ ¬test «rabbi-yehudah-b-ilai» r d) ↔ 0<d ∧ d≤r := by
  simp [test,«rabbi-yehudah-b-ilai»,«rabbi-yose-b-chalafta»] at * <;> omega

theorem sum (r a b : Nat) (h : test «rabbi-yose-b-chalafta» r a) :
    test «rabbi-yose-b-chalafta» r (a+b) ↔ b≤r-a := by
  simp [test] at * <;> omega

end Talmud.MealInterruptionDelay
