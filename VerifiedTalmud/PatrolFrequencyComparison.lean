import VerifiedTalmud.Catalog

/-!
SOURCE: Chullin 105a:10. Shmuel contrasts his daily inspection with his father’s twice-daily practice.
MODEL: Assume exact repetition of the reported frequencies across full days. Compare totals only, without pricing prevented losses or predicting returns.
-/
namespace Talmud.PatrolFrequencyComparison
open Catalog

def test (v : Person) (d n : Nat) := (v=«shmuel-(amora)» ∧ n=d) ∨ (v=«avuha-di-shmuel» ∧ n=2*d)

theorem criterion (d x y n : Nat) (q : test «shmuel-(amora)» d x) (h : test «avuha-di-shmuel» d y) :
    test «shmuel-(amora)» n (y-x) ↔ n=d := by
  simp [test,«shmuel-(amora)»,«avuha-di-shmuel»] at * <;> grind

theorem boundary (d e x : Nat) (q : test «shmuel-(amora)» d x) (h : test «avuha-di-shmuel» e x) :
    d=2*e ∧ d%2=0 ∧ (e<d ↔ 0<x) := by
  simp [test,«shmuel-(amora)»,«avuha-di-shmuel»] at * <;> grind

end Talmud.PatrolFrequencyComparison
