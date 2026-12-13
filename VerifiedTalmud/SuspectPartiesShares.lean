import VerifiedTalmud.Catalog

namespace Talmud.SuspectPartiesShares
open Catalog

/- SOURCE: Jerusalem Talmud Shevuot 7:1:4.
MODELING: Assume both parties are suspect. Test Meir's equal division in whole accounting units only, leaving Yose's return of the oath separate. -/

def split (p : Person) (amount : Nat) (worker : Nat) (owner : Nat) := p=«rabbi-meir» ∧ amount=worker+owner ∧ worker=owner

theorem oddClaim (amount : Nat) (worker : Nat) (owner : Nat) : ∀ n, amount=2*n+1 → ¬split «rabbi-meir» amount worker owner := by
  unfold split at *
  grind

theorem changeInValuation (amount : Nat) (worker : Nat) (owner : Nat) : split «rabbi-meir» amount worker owner → ∀ u v, split «rabbi-meir» (amount+2) u v → u=worker+1 ∧ v=owner+1 := by
  unfold split at *
  grind

end Talmud.SuspectPartiesShares
