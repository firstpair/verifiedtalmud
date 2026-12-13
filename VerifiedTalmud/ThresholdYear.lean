import VerifiedTalmud.Catalog

namespace Talmud.ThresholdYear
open Catalog

/- SOURCE: Bava Batra 155b:4.
MODELING: Compare Rava’s report with the alternative attributed to Rava bar Rav Sheila. Index the disputed year by limit without choosing an age. Only the time test is at issue. -/

def late (p : Person) (year : Nat) (limit : Nat) := p=rava ∧ year>limit

def early (year : Nat) (limit : Nat) := year≥limit

theorem exactDifference (year : Nat) (limit : Nat) : early year limit ∧ ¬late rava year limit ↔ year=limit := by
  unfold late early at *
  grind

theorem nextYearAlignment (year : Nat) (limit : Nat) : late rava (year+1) limit ↔ early year limit := by
  unfold late early at *
  grind

end Talmud.ThresholdYear
