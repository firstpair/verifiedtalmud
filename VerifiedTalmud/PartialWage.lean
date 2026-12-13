import VerifiedTalmud.Catalog

/-!
SOURCE: Shevuot 44b:9. Rabbi Yehuda requires a partial admission, illustrated by fifty claimed and twenty-five allegedly paid.
MODEL: Take the worker’s full claim as the agreed wage and the alleged prior payment as the disputed amount. Test only the admission condition.
-/
namespace Talmud.PartialWage
open Catalog

def test (v : Person) (wage paid : Nat) := v=«rabbi-yehudah-b-ilai» ∧ 0<wage-paid ∧ wage-paid<wage

theorem condition (w p : Nat) :
    test «rabbi-yehudah-b-ilai» w p ↔ 0<p ∧ p<w := by
  simp [test] at * <;> omega

theorem split (w p : Nat) (h : test «rabbi-yehudah-b-ilai» w p) :
    test «rabbi-yehudah-b-ilai» w (w-p) ∧ ((w-p=p) ↔ w=2*p) := by
  simp [test] at * <;> omega

end Talmud.PartialWage
