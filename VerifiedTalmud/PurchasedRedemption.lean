import VerifiedTalmud.Catalog

namespace Talmud.PurchasedRedemption
open Catalog

/- SOURCE: Arakhin 14b:13–14.
MODELING: Compare the market valuation with Rabbi Eliezer's fixed assessment at the full fifty per seed unit. Hold the Jubilee fraction constant at the full term and exclude any added fifth. -/

def fixed (p : Person) (units : Nat) (payment : Nat) := p=Person.eliezer ∧ payment=50*units

def valued (market : Nat) (payment : Nat) := payment=market

theorem whenPriceDecides (units : Nat) (market : Nat) (payment : Nat) : fixed Person.eliezer units payment ∨ valued market payment → (¬(fixed Person.eliezer units payment ↔ valued market payment) ↔ market≠50*units) := by
  unfold fixed valued at *
  grind

theorem magnitudeOfPremium (units : Nat) (market : Nat) (payment : Nat) : fixed Person.eliezer units payment ∨ valued market payment → market<payment → fixed Person.eliezer units payment ∧ payment-market=50*units-market ∧ market<50*units := by
  unfold fixed valued at *
  grind

end Talmud.PurchasedRedemption
