import VerifiedTalmud.Catalog

/-!
SOURCE: Avodah Zarah 25b:1. Shmuel limits the two-person permission and denies that even ten suffice in the contrasting case.
MODEL: Count groups of two through ten only. Keep group character uniform. No assessment of personal safety.
-/
namespace Talmud.SeclusionCounts
open Catalog

def test (v : Person) (qualified : Prop) (n : Nat) := v=«shmuel-(amora)» ∧ qualified ∧ 2≤n ∧ n≤10

theorem contrast (q : Prop) (n : Nat) (h : 2≤n) (k : n≤10) :
    ¬test «shmuel-(amora)» q n ↔ ¬test «shmuel-(amora)» q 10 := by
  simp [test] at * <;> grind

theorem short (q : Prop) (n : Nat) :
    (test «shmuel-(amora)» q (n+1) ∧ ¬test «shmuel-(amora)» q n) ↔ q ∧ n=1 := by
  simp [test] at * <;> grind

end Talmud.SeclusionCounts
