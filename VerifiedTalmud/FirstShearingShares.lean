import VerifiedTalmud.Catalog

/-!
SOURCE: Chullin 137b:2-4. Samuel and Rabbi Yohanan give different totals and priestly amounts in the opening reports.
MODEL: Scale each reported example by the same positive unit u. Compare the priestly allocation p and remainder r at the cited example sizes only. Do not extrapolate a general tax rate.
-/
namespace Talmud.FirstShearingShares
open Catalog

def test (v : Person) (u p r : Nat) := 0<u ∧ (v=«shmuel-(amora)» ∧ p=u ∧ p+r=60*u ∨ v=«rabbi-yochanan-b-napacha» ∧ p=5*u ∧ p+r=6*u)

theorem criterion (u p r x y : Nat) (h : test «shmuel-(amora)» u p r) (q : test «rabbi-yochanan-b-napacha» u x y) :
    y=p ∧ x=5*p ∧ r=59*y := by
  simp [test,«shmuel-(amora)»,«rabbi-yochanan-b-napacha»] at * <;> grind

theorem boundary (u p r x y : Nat) (h : test «shmuel-(amora)» u p r) (q : test «rabbi-yochanan-b-napacha» u x y) :
    p+r=10*(x+y) ∧ x>p ∧ y<r := by
  simp [test,«shmuel-(amora)»,«rabbi-yochanan-b-napacha»] at * <;> grind

end Talmud.FirstShearingShares
