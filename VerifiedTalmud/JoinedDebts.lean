import VerifiedTalmud.Catalog

namespace Talmud.JoinedDebts
open Catalog
set_option autoImplicit false

def borrower (p : Person) (b l : Nat) := p=«rabban-shimon-b-gamliel-(ii)» ∧ (b=1 ∧ l=3)

theorem exclusive (b l : Nat) (x : borrower «rabban-shimon-b-gamliel-(ii)» b l) : ¬ borrower «rabban-shimon-b-gamliel-(ii)» l b ∧ b+l=4 := by
  unfold borrower at *
  grind

theorem shape (b l : Nat) (h : b+l=4) : (borrower «rabban-shimon-b-gamliel-(ii)» b l ∨ borrower «rabban-shimon-b-gamliel-(ii)» l b) ↔ b=1 ∨ l=1 := by
  unfold borrower at *
  grind

end Talmud.JoinedDebts
