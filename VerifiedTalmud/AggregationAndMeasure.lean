import VerifiedTalmud.Catalog

namespace Talmud.AggregationAndMeasure
open Catalog

/- SOURCE: Sotah 9a:5–6.
MODELING: Distinguish combining the acts into one account from preserving their measure. Use additive positive units as an illustrative reading of the two functions. -/

def account (first : Nat) (second : Nat) (combined : Nat) := combined=first+second

def measure (combined : Nat) (assessment : Nat) := assessment=combined

theorem noDiscountFollows (first : Nat) (second : Nat) (combined : Nat) (assessment : Nat) : account first second combined → measure combined assessment → 0<first → 0<second → first<assessment ∧ second<assessment := by
  unfold account measure at *
  grind

theorem recoveringTheUnobservedShare (first : Nat) (second : Nat) (combined : Nat) (assessment : Nat) : account first second combined → measure combined assessment → second=assessment-first ∧ (assessment=first ↔ second=0) := by
  unfold account measure at *
  grind

end Talmud.AggregationAndMeasure
