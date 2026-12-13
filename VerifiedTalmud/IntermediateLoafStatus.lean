import VerifiedTalmud.Catalog

/-!
SOURCE: Menachot 47a:10-11. The reply distinguishes Rabbi from Rabbi Elazar son of Rabbi Shimon through invalidation when the loaves leave the courtyard.
MODEL: Compare only the intermediate stage of the reported dispute. Track susceptibility to invalidation by departure rather than permission to eat.
-/
namespace Talmud.IntermediateLoafStatus
open Catalog

def test (v : Person) (n x k : Nat) := x≤n ∧ ((v=«rabi» ∧ k=x) ∨ (v=«rabbi-elazar-b-shimon» ∧ k=0))

theorem criterion (n x k : Nat) :
    (test «rabi» n x k ∧ test «rabbi-elazar-b-shimon» n x k) ↔ x=0 ∧ k=0 := by
  simp [test,«rabi»,«rabbi-elazar-b-shimon»] at * <;> grind

theorem boundary (n x y k : Nat) (h : test «rabi» n x k) (q : test «rabbi-elazar-b-shimon» n x y) :
    (n-y)-(n-k)=x ∧ (y<k ↔ 0<x) := by
  simp [test,«rabi»,«rabbi-elazar-b-shimon»] at * <;> grind

end Talmud.IntermediateLoafStatus
