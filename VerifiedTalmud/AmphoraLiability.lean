import VerifiedTalmud.Catalog

namespace Talmud.AmphoraLiability
open Catalog

/- SOURCE: Jerusalem Talmud Sanhedrin 8:8:1.
MODELING: Isolate the monetary consequence for one broken vessel. Take the stated legal status as input and assume full compensation when liable. No criteria for that status are modeled. -/

def account (amount : Nat) (owed : Nat) (liableStatus : Prop) := (liableStatus ∧ owed=amount) ∨ (¬liableStatus ∧ owed=0)

theorem recoveringStatus (amount : Nat) (owed : Nat) (liableStatus : Prop) : account amount owed liableStatus → 0<amount → (owed=0 ↔ ¬liableStatus) := by
  unfold account at *
  grind

theorem incompatibleAwards (amount : Nat) (owed : Nat) : account amount owed True ∧ account amount owed False ↔ amount=0 ∧ owed=0 := by
  unfold account at *
  grind

end Talmud.AmphoraLiability
