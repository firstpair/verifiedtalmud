import VerifiedTalmud.Catalog

namespace Talmud.SeparateLottery
open Catalog

/- SOURCE: Yoma 28a:3–4.
MODELING: Rava’s objection asks for an independent lottery. Model a common lottery that assigns both tasks to its winner, using local indices for participants. -/

def separateLottery (p : Person) (winner : Nat) (ashes : Nat) (logs : Nat) := p=rava ∧ (ashes=winner ∧ logs=winner)

theorem criterion (winner : Nat) (ashes : Nat) (logs : Nat) (h : separateLottery rava winner ashes logs) : ashes=logs := by
  unfold separateLottery at *
  grind

theorem consequence (winner : Nat) (ashes : Nat) (logs : Nat) (h : separateLottery rava winner ashes logs) (k : Nat) : separateLottery rava winner ashes k ↔ k=logs := by
  unfold separateLottery at *
  grind

end Talmud.SeparateLottery
