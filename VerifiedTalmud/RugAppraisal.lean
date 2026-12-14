import VerifiedTalmud.Catalog

namespace Talmud.RugAppraisal
open Catalog

/- SOURCE: Taanit 22a:1.
MODELING: Abba bases the quotation on purchase cost. Distinguish that figure from an independent market assessment not given in the narrative. -/

def cost (paid : Nat) (estimate : Nat) := estimate=paid

theorem premium (paid : Nat) (estimate : Nat) (market : Nat) : cost paid estimate → ∀ d : Nat, (estimate+d≤market ↔ paid+d≤market) := by
  unfold cost at *
  grind

theorem openQuestion (paid : Nat) (estimate : Nat) : cost paid estimate → 0<paid → ∃ low high : Nat, low<estimate ∧ estimate<high := by
  unfold cost; intro h k; exact ⟨0,paid+1,by omega⟩

end Talmud.RugAppraisal
