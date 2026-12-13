import VerifiedTalmud.Catalog

/-!
SOURCE: Kiddushin 43a:16. The objection contrasts assigning one of three as agent with assigning all as agents.
MODEL: Assume at least one agent, two distinct witnesses and no dual role, counting only those sent. Let a and w count assigned roles and n the available people.
-/
namespace Talmud.AgentWitnessPartition
open Catalog

def test (n a w : Nat) := 1≤a ∧ 2≤w ∧ a+w≤n

theorem criterion (n a w : Nat) (h : test n a w) :
    3≤n ∧ (n=3 → a=1 ∧ w=2) := by
  simp [test] at * <;> omega

theorem boundary (n a : Nat) :
    (test n a 2 ↔ 0<a ∧ 2≤n-a) ∧ ¬test n n 2 := by
  simp [test] at * <;> omega

end Talmud.AgentWitnessPartition
