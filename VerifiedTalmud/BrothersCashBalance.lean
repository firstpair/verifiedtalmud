import VerifiedTalmud.Catalog

namespace Talmud.BrothersCashBalance
open Catalog

/- SOURCE: Bava Kamma 9a:9–11.
MODELING: Model the proposed explanation of Asi's report after the creditor takes the whole parcel. Compare equal division with restoration of equal net holdings, ignoring other funds. -/

def redistribution (cash : Nat) (transfer : Nat) := transfer≤cash ∧ transfer=cash-transfer

theorem halfNecessary (cash : Nat) (transfer : Nat) : redistribution cash transfer ↔ transfer+transfer=cash := by
  unfold redistribution at *
  grind

theorem indivisibleRemainder (cash : Nat) (transfer : Nat) : cash=2*transfer+1 → ¬∃ n : Nat, redistribution cash n := by
  unfold redistribution at *
  grind

end Talmud.BrothersCashBalance
