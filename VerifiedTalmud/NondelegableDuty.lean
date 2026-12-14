import VerifiedTalmud.Catalog

namespace Talmud.NondelegableDuty
open Catalog

/- SOURCE: Moed Katan 9b:1.
MODELING: For duties in the cited category of personal necessity, represent obligations as distinct tasks. Others counts those that could be done by another person among a larger pool. -/

def coverage (duties : Nat) (others : Nat) (personal : Nat) := others≤duties ∧ duties-others≤personal

theorem unavoidableWork (duties : Nat) (others : Nat) (personal : Nat) : others≤duties → (coverage duties others personal ↔ duties≤personal+others) := by
  unfold coverage at *
  grind

theorem lossOfDelegation (duties : Nat) (others : Nat) (personal : Nat) : coverage duties others personal → personal=duties-others → 0<others → ¬coverage duties (others-1) personal := by
  unfold coverage at *
  grind

end Talmud.NondelegableDuty
