import VerifiedTalmud.Catalog

namespace Talmud.AccumulatingSprinklings
open Catalog

/- SOURCE: Zevachim 93a:10–11.
MODELING: Use Rava's analysis of the purification precedent. Contrast the combined-measure test with sufficiency of an initial positive amount. No transfer to the garment is made. -/

def combined (p : Person) (first : Nat) (second : Nat) (required : Nat) := p=rava ∧ first+second≥required

def initial (first : Nat) := 0<first

theorem laterContribution (first : Nat) (second : Nat) (required : Nat) : first<required → (combined rava first second required ↔ required-first≤second) := by
  unfold combined at *
  grind

theorem twoIncompleteMeasures (required : Nat) : 1<required → combined rava 1 (required-1) required ∧ 1<required ∧ required-1<required := by
  unfold combined at *
  grind

end Talmud.AccumulatingSprinklings
