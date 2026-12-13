import VerifiedTalmud.Catalog

namespace Talmud.TokenSaltObjection
open Catalog

/- SOURCE: Menachot 21a:5–7.
MODELING: Use a positive notional threshold for a change of status to distinguish the serious salting in Zeiri's report from the proposed token quantity. No physical measure is specified by the passage. -/

def changed (p : Person) (amount : Nat) (threshold : Nat) := p=«zeiri» ∧ threshold≤amount

def token (amount : Nat) (threshold : Nat) := 0<amount ∧ amount<threshold

theorem missingArgument (threshold : Nat) : (∃ n, token n threshold) ↔ 1<threshold := by
  unfold token
  constructor
  · rintro ⟨n,h⟩; grind
  · intro h; exact ⟨1, by grind⟩

theorem smallestCumulativeChange (amount : Nat) (threshold : Nat) : token amount threshold → ∀ n, changed «zeiri» (amount+n) threshold ↔ threshold-amount≤n := by
  unfold changed token at *
  grind

end Talmud.TokenSaltObjection
