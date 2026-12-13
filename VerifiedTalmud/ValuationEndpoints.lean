import VerifiedTalmud.Catalog

namespace Talmud.ValuationEndpoints
open Catalog

/- SOURCE: Arakhin 7b:17–21.
MODELING: Use integral sela amounts from one through fifty for the full fifty valuation. Compare Meir’s endpoint reading with the sages’ means test. -/

def endpoints (p : Person) (funds : Nat) (due : Nat) := p=«rabbi-meir» ∧ ((funds<50 ∧ due=1) ∨ (funds≥50 ∧ due=50))

def means (funds : Nat) (due : Nat) := due=funds

theorem agreementBoundary (funds : Nat) (due : Nat) : 1≤funds → funds≤50 → means funds due → (endpoints «rabbi-meir» funds due ↔ funds=1 ∨ funds=50) := by
  unfold endpoints means at *
  grind

theorem maximumGap (funds : Nat) (due : Nat) : 1≤funds → funds<50 → endpoints «rabbi-meir» funds due → funds-due≤48 ∧ (funds-due=48 ↔ funds=49) := by
  unfold endpoints at *
  grind

end Talmud.ValuationEndpoints
