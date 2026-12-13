import VerifiedTalmud.Catalog

namespace Talmud.OrphanGrade
open Catalog

/- SOURCE: Gittin 50a:6–10.
MODELING: Rava’s answer to the orphan-property objection compares the injured party’s best with the payer’s poorest. Model ordered grades in a common scale and use only exact equality of those extremes. -/

def compatible (p : Person) (best : Nat) (low : Nat) (high : Nat) := p=rava ∧ (best=low ∧ low≤high)

theorem criterion (best : Nat) (low : Nat) (high : Nat) (h : compatible rava best low high) (n : Nat) : compatible rava best low (high+n) := by
  unfold compatible at *
  grind

theorem consequence (best : Nat) (low : Nat) (high : Nat) (h : compatible rava best low high) (a : low<high) : best<high := by
  unfold compatible at *
  grind

end Talmud.OrphanGrade
