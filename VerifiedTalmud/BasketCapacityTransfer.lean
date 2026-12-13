import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Pesachim 10:1:9. Rabbi Zeira’s question about the four or five baskets is answered from the three-seah treasury measure.
MODEL: Apply the proposed capacity equivalence to full baskets. These are possible volumes, not claims that all baskets must be filled or that a specific clearance is permitted.
-/
namespace Talmud.BasketCapacityTransfer
open Catalog

def test (v : Person) (n x : Nat) := v=«rav-zera» ∧ ((n=4 ∨ n=5) ∧ x=3*n)

theorem criterion (n x : Nat) (q : test «rav-zera» n x) :
    (x=12 ∨ x=15) ∧ 9<x := by
  simp [test] at * <;> grind

theorem boundary (n x m y : Nat) (q : test «rav-zera» n x) (p : test «rav-zera» m y) (r : x<y) :
    m=n+1 ∧ y-x=3 := by
  simp [test] at * <;> grind

end Talmud.BasketCapacityTransfer
