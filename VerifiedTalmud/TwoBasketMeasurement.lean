import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Orlah 2:1:21. Uncertain awareness is tested with baskets of two hundred and fewer than two hundred.
MODEL: Use the measured total 202 and at most two additional seahs. Track what measurement establishes independently of the disputed rule of awareness.
-/
namespace Talmud.TwoBasketMeasurement
open Catalog

def test (n x : Nat) := n≤200 ∧ x≤2 ∧ n+x=202

theorem criterion (n x : Nat) (h : test n x) :
    n=200 ∧ x=2 := by
  simp [test] at * <;> grind

theorem boundary (n x : Nat) (h : n≤200) (p : x≤2) :
    ¬test n x ↔ n+x≤201 := by
  simp [test] at * <;> grind

end Talmud.TwoBasketMeasurement
