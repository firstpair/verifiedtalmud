import VerifiedTalmud.Catalog

namespace Talmud.RescueAccounting
open Catalog

/- SOURCE: Shabbat 120a:6.
MODELING: Model Rava's two constraints on a settlement after Sabbath by assuming compensation of at least labor cost and no benefit beyond the value returned. This feasibility model does not set a legal rate. -/

def settlement (p : Person) (labor : Nat) (value : Nat) (payment : Nat) := p=rava ∧ labor≤payment ∧ payment≤value

theorem feasibleInterval (labor : Nat) (value : Nat) : (∃ n, settlement rava labor value n) ↔ labor≤value := by
  unfold settlement
  constructor
  · rintro ⟨n,h⟩
    grind
  · intro h
    exact ⟨labor,by grind⟩

theorem uniqueBoundary (labor : Nat) (value : Nat) (payment : Nat) : settlement rava labor value payment → labor=value → payment=labor := by
  unfold settlement at *
  grind

end Talmud.RescueAccounting
