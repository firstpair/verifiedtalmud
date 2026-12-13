import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Kamma 42b:9. Rava contrasts fixed thirty with assessed value to explain a proposed inference rejected by the verse.
MODEL: Model the numerical comparison in the forewarned case only. Treat the assessed amount as a whole number and do not extend the result to a different liability category.
-/
namespace Talmud.FixedThirtyComparison
open Catalog

def test (v : Person) (f : Prop) (x n : Nat) := v=«rava» ∧ ((f ∧ n=30 ∨ ¬f ∧ n=x))

theorem criterion (x m n : Nat) (h : test «rava» True x m) (q : test «rava» False x n) :
    (n<m ↔ x<30) ∧ (m<n ↔ 30<x) := by
  simp [test] at * <;> grind

theorem boundary (x y : Nat) :
    test «rava» True x y ∧ test «rava» False x y ↔ x=30 ∧ y=30 := by
  simp [test] at * <;> grind

end Talmud.FixedThirtyComparison
