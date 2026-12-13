import VerifiedTalmud.Catalog

namespace Talmud.VoluntaryReimbursement
open Catalog

/- SOURCE: Jerusalem Talmud Nedarim 4:8:1–2.
MODELING: The shopkeeper can receive reimbursement but cannot compel payment in court. Allow partial voluntary repayments up to the outlay, with no compulsory component. -/

def voluntaryReimbursement (expense : Nat) (paid : Nat) (balance : Nat) (forced : Nat) := expense=paid+balance ∧ forced=0

theorem criterion (expense : Nat) (paid : Nat) (balance : Nat) (forced : Nat) (h : voluntaryReimbursement expense paid balance forced) (u : paid<expense) : forced<balance := by
  unfold voluntaryReimbursement at *
  grind

theorem consequence (expense : Nat) (balance : Nat) (forced : Nat) : voluntaryReimbursement expense expense balance forced ↔ balance=0 ∧ forced=0 := by
  unfold voluntaryReimbursement at *
  grind

end Talmud.VoluntaryReimbursement
