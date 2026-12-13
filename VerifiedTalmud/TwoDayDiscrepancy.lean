import VerifiedTalmud.Catalog

namespace Talmud.TwoDayDiscrepancy
open Catalog

/- SOURCE: Sanhedrin 41b:10.
MODELING: Rava’s third versus fifth challenge. For an illustrative single missed addition each reported date is the true date or one later. -/

def plausible (p : Person) (actual : Nat) (first : Nat) (second : Nat) := p=rava ∧ actual≤first ∧ first≤actual+1 ∧ actual≤second ∧ second≤actual+1

theorem boundedDisagreement (actual : Nat) (first : Nat) (second : Nat) : plausible rava actual first second → first≤second+1 ∧ second≤first+1 := by
  unfold plausible at *
  grind

theorem reportedDiscrepancy (actual : Nat) : ¬plausible rava actual 3 5 := by
  unfold plausible at *
  grind

end Talmud.TwoDayDiscrepancy
