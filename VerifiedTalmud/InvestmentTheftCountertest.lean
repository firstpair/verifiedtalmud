import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Bava Kamma 4:1:6. Rabbi Yose son of Rabbi Abun asks whether the smaller investor could escape loss on investments of fifty and one hundred fifty.
MODEL: Test strictly proportional allocation of the fifty stolen against that possibility. Use half-units x and y of loss and assume both bear losses in the ratio one to three.
-/
namespace Talmud.InvestmentTheftCountertest
open Catalog

def test (v : Person) (x y : Nat) := v=«rebbi-yose-b-rebbu-abun» ∧ (x+y=100 ∧ y=3*x)

theorem criterion (x y : Nat) (q : test «rebbi-yose-b-rebbu-abun» x y) :
    x=25 ∧ y=75 ∧ 0<x := by
  simp [test] at * <;> grind

theorem boundary (x y : Nat) (q : test «rebbi-yose-b-rebbu-abun» x y) :
    300-y=3*(100-x) ∧ 100-x+(300-y)=300 := by
  simp [test] at * <;> grind

end Talmud.InvestmentTheftCountertest
