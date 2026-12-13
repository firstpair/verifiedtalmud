import VerifiedTalmud.Catalog

/-!
SOURCE: Chullin 45a:5. Joshua ben Levi combines separate areas of loss toward the issar measure.
MODEL: Use common integral area units and disjoint contributions. Exclude the separate majority test for cases without loss.
-/
namespace Talmud.IssarAccumulation
open Catalog

def test (v : Person) (measure first second : Nat) := v=«rabbi-yehoshua-b-levi» ∧ measure≤first+second

theorem criterion (m a b : Nat) (_h : a<m) :
    test «rabbi-yehoshua-b-levi» m a b ↔ m-a≤b := by
  simp [test] at * <;> grind

theorem boundary (m a b : Nat) (_h : test «rabbi-yehoshua-b-levi» m a b) (_k : ¬test «rabbi-yehoshua-b-levi» m a 0) (_l : ¬test «rabbi-yehoshua-b-levi» m 0 b) :
    0<a ∧ 0<b ∧ a+b<2*m := by
  simp [test] at * <;> grind

end Talmud.IssarAccumulation
