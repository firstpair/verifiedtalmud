import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Kamma 88a:3. Rabbi Yehuda removes humiliation from the five heads of compensation in this case.
MODEL: Use the English explanation of the disputed component. Aggregate the four uncontested amounts and compare the five-head total.
-/
namespace Talmud.HumiliationComponent
open Catalog

def test (v : Person) (other humiliation paid : Nat) := v=«rabbi-yehudah-b-ilai» ∧ paid+humiliation=other+humiliation

theorem recover (a h p : Nat) (k : test «rabbi-yehudah-b-ilai» a h p) :
    a+h-p=h ∧ p≤a+h := by
  simp [test] at * <;> omega

theorem reallocate (a h p k : Nat) (x : test «rabbi-yehudah-b-ilai» a h p) :
    test «rabbi-yehudah-b-ilai» (a+k) (h-k) p ↔ k=0 := by
  simp [test] at * <;> omega

end Talmud.HumiliationComponent
