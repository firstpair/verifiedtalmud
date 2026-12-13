import VerifiedTalmud.Catalog

namespace Talmud.GroupWarning
open Catalog

/- SOURCE: Jerusalem Talmud Sotah 1:2:3.
MODELING: Use an explicitly hypothetical inclusive group-size limit to test Yudan’s two-person inference against the question about one hundred. No actual cutoff is claimed. -/

def pair (p : Person) (limit : Nat) := p=«rabbi-yudan» ∧ 2≤limit

def hundred (limit : Nat) := 100≤limit

theorem openRange (limit : Nat) : pair «rabbi-yudan» limit ∧ ¬hundred limit ↔ 2≤limit ∧ limit≤99 := by
  unfold pair hundred at *
  grind

theorem largerCommitment (limit : Nat) : hundred limit → pair «rabbi-yudan» limit ∧ limit-2≥98 := by
  unfold pair hundred at *
  grind

end Talmud.GroupWarning
