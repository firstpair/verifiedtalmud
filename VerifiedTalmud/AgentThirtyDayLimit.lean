import VerifiedTalmud.Catalog

/-!
SOURCE: Ketubot 70b:6-7. One proposed answer limits reliance on an agent to thirty days.
MODEL: Test the duration premise of the answer only with whole elapsed days and an additional positive interval, without endorsing the proposal as final.
-/
namespace Talmud.AgentThirtyDayLimit
open Catalog

def test (d x : Nat) := 0<x ∧ d+x≤30

theorem criterion (d x : Nat) (q : test d x) :
    (¬test d (x+1) ↔ x=30-d) ∧ d<30 := by
  simp [test] at * <;> grind

theorem boundary (d x y : Nat) (q : 0<x) (r : 0<y) :
    test d (x+y) ↔ test d x ∧ test (d+x) y := by
  simp [test] at * <;> grind

end Talmud.AgentThirtyDayLimit
