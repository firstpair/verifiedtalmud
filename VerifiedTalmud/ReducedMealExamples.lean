import VerifiedTalmud.Catalog

/-!
SOURCE: Taanit 30a:7. Yehuda changes two dishes to one and ten companions or cups to five after the stated time.
MODEL: Test a common exact halving on these illustrative counts. Do not infer a rule for all other meals.
-/
namespace Talmud.ReducedMealExamples
open Catalog

def test (v : Person) (usual reduced : Nat) := v=«rabbi-yehudah-b-ilai» ∧ (usual=2 ∨ usual=10) ∧ usual=2*reduced

theorem criterion (u r x y : Nat) (_h : test «rabbi-yehudah-b-ilai» u r) (_k : test «rabbi-yehudah-b-ilai» x y) :
    u+x=2*(r+y) ∧ (r=y ↔ u=x) := by
  simp [test] at * <;> grind

theorem boundary (u r x y : Nat) (_h : test «rabbi-yehudah-b-ilai» u r) (_k : test «rabbi-yehudah-b-ilai» x y) :
    r+y=6 ↔ u≠x := by
  simp [test] at * <;> grind

end Talmud.ReducedMealExamples
