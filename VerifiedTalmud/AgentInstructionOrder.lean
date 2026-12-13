import VerifiedTalmud.Catalog

/-!
SOURCE: Ketubot 85a:6-7. Rav Ashi distinguishes recovering the note first from paying first. The reply holds the agent responsible under either wording.
MODEL: Assume the same loss in each affected transaction. Count reimbursements by instruction type, without deciding other forms of agency.
-/
namespace Talmud.AgentInstructionOrder
open Catalog

def test (v : Person) (noteFirst payFirst reimbursements : Nat) (reply : Prop) := v=«rav-ashi» ∧ (reply ∧ reimbursements=noteFirst+payFirst ∨ ¬reply ∧ reimbursements=noteFirst)

theorem criterion (n p a b : Nat) (h : test «rav-ashi» n p a False) (k : test «rav-ashi» n p b True) :
    b-a=p ∧ (a=b ↔ p=0) := by
  simp [test] at * <;> grind

theorem boundary (n p a b : Nat) (h : test «rav-ashi» n p a False) (k : test «rav-ashi» n p b True) :
    2*a<b ↔ n<p := by
  simp [test] at * <;> grind

end Talmud.AgentInstructionOrder
