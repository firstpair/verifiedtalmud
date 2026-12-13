import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Shekalim 3:2:9. Rabbi Yehoshua ben Levi treats up to a reviit as pure and more as impure under the carcass rule.
MODEL: Use common exact subdivisions with q units to a reviit and only this impurity ground.
-/
namespace Talmud.MuleBloodLimit
open Catalog

def test (v : Person) (q x : Nat) := v=«rabbi-yehoshua-b-levi» ∧ (x≤q)

theorem criterion (q x k : Nat) (h : test «rabbi-yehoshua-b-levi» q x) :
    ¬test «rabbi-yehoshua-b-levi» q (x+k) ↔ q-x<k := by
  simp [test] at * <;> grind

theorem boundary (q x y : Nat) (h : test «rabbi-yehoshua-b-levi» q x) (k : test «rabbi-yehoshua-b-levi» q y) (r : ¬test «rabbi-yehoshua-b-levi» q (x+y)) :
    0<x ∧ 0<y ∧ (q<2*x ∨ q<2*y) := by
  simp [test] at * <;> grind

end Talmud.MuleBloodLimit
