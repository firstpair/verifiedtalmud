import VerifiedTalmud.Catalog

namespace Talmud.AgentPayment
open Catalog

/- SOURCE: Jerusalem Talmud Kiddushin 3:4:6.
MODELING: Ammi’s instruction to pay fifty with the court aware of the payment against one hundred. Model credited amounts only and no independent ruling on agency. -/

def account (p : Person) (paid : Nat) (balance : Nat) := p=«rabbi-ammi» ∧ paid=50 ∧ paid+balance=100

theorem outstandingHalf (paid : Nat) (balance : Nat) : account «rabbi-ammi» paid balance → paid=balance ∧ balance<100 := by
  unfold account at *
  grind

theorem overcollectionTest (paid : Nat) (balance : Nat) (later : Nat) : account «rabbi-ammi» paid balance → (100<paid+later ↔ balance<later) := by
  unfold account at *
  grind

end Talmud.AgentPayment
