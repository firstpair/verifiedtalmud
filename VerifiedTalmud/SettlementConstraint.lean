import VerifiedTalmud.Catalog

namespace Talmud.SettlementConstraint
open Catalog

/- SOURCE: Yevamot 63b:5.
MODELING: Isolate the financial qualification in Rava’s second saying. Read a large ketubah here as exceeding available funds. This models only the stated constraint. -/

def constrained (p : Person) (settlement : Nat) (available : Nat) := p=rava ∧ available<settlement

theorem exactRelief (settlement : Nat) (available : Nat) (addition : Nat) : constrained rava settlement available → (¬constrained rava settlement (available+addition) ↔ settlement-available≤addition) := by
  unfold constrained at *
  grind

theorem offsettingChanges (settlement : Nat) (available : Nat) (addition : Nat) : constrained rava settlement available → ∀ n : Nat, (¬constrained rava (settlement+n) (available+addition) ↔ settlement-available+n≤addition) := by
  unfold constrained at *
  grind

end Talmud.SettlementConstraint
