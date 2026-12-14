import VerifiedTalmud.Catalog

namespace Talmud.EffectivePayment
open Catalog

/- SOURCE: Gittin 74a:9.
MODELING: Compare the two readings after the stipulated payment actually arrives. Evaluate the retrospective status at a time query, not prospective reliance. -/

def huna (p : Person) (delivery : Nat) (query : Nat) := p=«rav-huna» ∧ delivery≤query

def yehuda (p : Person) (payment : Nat) (query : Nat) := p=«rav-yehudah-b-yechezkel» ∧ payment≤query

theorem intervalOfDifference (delivery : Nat) (payment : Nat) (query : Nat) : delivery≤payment → (¬(huna «rav-huna» delivery query ↔ yehuda «rav-yehudah-b-yechezkel» payment query) ↔ delivery≤query ∧ query<payment) := by
  unfold huna yehuda at *
  grind

theorem recoveryOfDates (delivery : Nat) (payment : Nat) : delivery≤payment → (∀ n : Nat, huna «rav-huna» delivery n ↔ yehuda «rav-yehudah-b-yechezkel» payment n) → delivery=payment := by
  unfold huna yehuda
  intro h g
  specialize g delivery
  grind

end Talmud.EffectivePayment
