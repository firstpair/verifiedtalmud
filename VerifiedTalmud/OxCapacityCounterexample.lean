import VerifiedTalmud.Catalog

/-!
SOURCE: Avodah Zarah 16a:12. Rav Ashi reports Zevida’s claim of twice the work after the waiting period.
MODEL: Take the numerical comparison literally in common positive work units for the reported example only.
-/
namespace Talmud.OxCapacityCounterexample
open Catalog

def test (v : Person) (x y : Nat) := v=«rav-ashi» ∧ (0<x ∧ y=2*x)

theorem criterion (x y : Nat) (h : test «rav-ashi» x y) :
    x<y ∧ y-x=x := by
  simp [test] at * <;> grind

theorem boundary (x y k : Nat) (h : test «rav-ashi» x y) :
    y-k≤x ↔ x≤k := by
  simp [test] at * <;> grind

end Talmud.OxCapacityCounterexample
