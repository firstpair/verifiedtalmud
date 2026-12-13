import VerifiedTalmud.Catalog

namespace Talmud.DecliningResidual
open Catalog

/- SOURCE: Bava Kamma 10b:26–27.
MODELING: Compare immediate and later valuation of the residual property in a common nonnegative unit. Assume it does not appreciate and neither valuation exceeds original value. -/

def orderCase (live : Nat) (initial : Nat) (later : Nat) := later≤initial ∧ initial≤live

def immediate (live : Nat) (initial : Nat) (award : Nat) := award+initial=live

theorem subsequentLoss (live : Nat) (initial : Nat) (later : Nat) (award : Nat) : orderCase live initial later → immediate live initial award → live-(award+later)=initial-later := by
  unfold orderCase immediate at *
  grind

theorem whenTimingMatters (live : Nat) (initial : Nat) (later : Nat) (award : Nat) : immediate live initial award → (award+later=live ↔ initial=later) := by
  unfold immediate at *
  grind

end Talmud.DecliningResidual
