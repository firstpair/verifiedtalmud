import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Terumot 11:2:5. Rabbi Meir’s refusal to disregard fruit juice is compared with another any-amount case.
MODEL: Treat a detectable positive portion as independently relevant despite added other material. No conversion between laws of impurity.
-/
namespace Talmud.JuicePersistenceComparison
open Catalog

def test (v : Person) (j t : Nat) := v=«rabbi-meir» ∧ (0<j ∧ j≤t)

theorem criterion (j t k : Nat) (q : test «rabbi-meir» j t) :
    test «rabbi-meir» j (t+k) ∧ test «rabbi-meir» j (2*t+1) ∧ 2*j<2*t+1 := by
  simp [test] at * <;> grind

theorem boundary (j t x y : Nat) (q : j≤t) (k : x≤y) :
    test «rabbi-meir» (j+x) (t+y) ↔ test «rabbi-meir» j t ∨ test «rabbi-meir» x y := by
  simp [test] at * <;> grind

end Talmud.JuicePersistenceComparison
