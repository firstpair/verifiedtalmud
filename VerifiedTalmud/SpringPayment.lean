import VerifiedTalmud.Catalog

namespace Talmud.SpringPayment
open Catalog

/- SOURCE: Bava Kamma 81b:2.
MODELING: Compare the rejected payment rider of Rabba bar Rav Huna with access without payment in the stated public use. Hold all nonmonetary conditions fixed. -/

def paid (p : Person) (price : Nat) (budget : Nat) := p=«rabbah-b-rav-huna» ∧ price≤budget

theorem additionalFunds (price : Nat) (budget : Nat) : ¬paid «rabbah-b-rav-huna» price budget → ∀ n : Nat, paid «rabbah-b-rav-huna» price (budget+n) ↔ price-budget≤n := by
  unfold paid at *
  grind

theorem universalAccess (price : Nat) : (∀ n : Nat, paid «rabbah-b-rav-huna» price n) ↔ price=0 := by
  unfold paid
  constructor
  · intro h; have k := h 0; grind
  · intro h n; grind

end Talmud.SpringPayment
