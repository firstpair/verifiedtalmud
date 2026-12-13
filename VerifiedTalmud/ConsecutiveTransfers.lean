import VerifiedTalmud.Catalog

namespace Talmud.ConsecutiveTransfers
open Catalog

/- SOURCE: Bava Kamma 68a:6–8.
MODELING: Compare the reported payments for a second theft before and after sale. Hold principal value fixed and add nominal awards to different recipients for comparison. -/

def noSale (value : Nat) (first : Nat) (second : Nat) (combined : Nat) := first=2*value ∧ second=value ∧ combined=first+second

def sale (value : Nat) (first : Nat) (second : Nat) (combined : Nat) := (first=4*value ∨ first=5*value) ∧ second=2*value ∧ combined=first+second

theorem beforeAndAfter (value : Nat) (first : Nat) (second : Nat) (combined : Nat) : noSale value first second combined → ∀ a b c : Nat, sale value a b c → c=2*combined ∨ c=2*combined+value := by
  unfold noSale sale at *
  grind

theorem identifyingTheMultiplier (value : Nat) (first : Nat) (second : Nat) (combined : Nat) : sale value first second combined → 0<value → (combined=6*value ↔ first=4*value) := by
  unfold sale at *
  grind

end Talmud.ConsecutiveTransfers
