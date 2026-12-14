import VerifiedTalmud.Catalog

/-!
SOURCE: Chullin 84a:20. The reading of from your cattle and flock excludes exhausting either stock.
MODEL: Assume positive herds and count amounts consumed in each. Apply the two reservations separately without deriving any recommended quantities.
-/
namespace Talmud.TwoFlockReserve
open Catalog

def test (c f x y : Nat) := x<c ∧ y<f

theorem criterion (c f x y : Nat) (h : test c f x y) :
    x+y+2≤c+f ∧ (x+y+2=c+f → x+1=c ∧ y+1=f) := by
  simp [test] at * <;> grind

theorem boundary (c f : Nat) (p : 0<c) (q : 2≤f) :
    test c f (c-1) (f-1) ∧ ¬test c f c (f-2) ∧ c-1+(f-1)=c+(f-2) := by
  simp [test] at * <;> grind

end Talmud.TwoFlockReserve
