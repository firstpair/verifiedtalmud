import VerifiedTalmud.Catalog

/-!
SOURCE: Yoma 37a:15. Ben Katin’s twelve spigots allow all twelve priests to prepare together.
MODEL: Assume one functioning outlet per simultaneous user with no sharing. Count unavailable outlets and priests deferred.
-/
namespace Talmud.BasinConcurrentCapacity
open Catalog

def test (v : Person) (x d : Nat) := v=«ben-qatin» ∧ (x≤12 ∧ d≤12 ∧ 12-d≤12-x)

theorem criterion (x d : Nat) :
    test «ben-qatin» x d ↔ d≤12 ∧ x≤d := by
  simp [test] at * <;> grind

theorem boundary (x d : Nat) (q : test «ben-qatin» x d) :
    (test «ben-qatin» x 0 ↔ x=0) ∧ (d=x → 12-d=12-x) := by
  simp [test] at * <;> grind

end Talmud.BasinConcurrentCapacity
