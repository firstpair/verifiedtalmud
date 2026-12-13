import VerifiedTalmud.Catalog

namespace Talmud.MissingSignatures
open Catalog

/- SOURCE: Gittin 81b:22.
MODELING: Use only the four listed pairs defining the disputed class of folded deeds. No decision is inferred for further sizes. -/

def casesFor (a b : Person) (ties witnesses : Nat) := a=«rabbi-shimon-b-nannas» ∧ b=Person.akiva ∧ ((ties=7 ∧ witnesses=6) ∨ (ties=6 ∧ witnesses=5) ∨ (ties=5 ∧ witnesses=4) ∨ (ties=4 ∧ witnesses=3))

theorem characterizingTheList (ties : Nat) (witnesses : Nat) : casesFor «rabbi-shimon-b-nannas» Person.akiva ties witnesses ↔ ties=witnesses+1 ∧ 3≤witnesses ∧ witnesses≤6 := by
  unfold casesFor at *
  grind

theorem extendingADeed (ties : Nat) (witnesses : Nat) : casesFor «rabbi-shimon-b-nannas» Person.akiva ties witnesses → (casesFor «rabbi-shimon-b-nannas» Person.akiva (ties+1) (witnesses+1) ↔ ties<7) := by
  unfold casesFor at *
  grind

end Talmud.MissingSignatures
