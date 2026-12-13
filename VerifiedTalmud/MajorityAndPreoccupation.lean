import VerifiedTalmud.Catalog

namespace Talmud.MajorityAndPreoccupation
open Catalog

/- SOURCE: Ketubot 6b:11.
MODELING: Analyze the response that most are proficient while preoccupation concerns those who are not. Assume an exhaustive partition and count only exemptions explained by this ground. -/

def grouped (total : Nat) (expert : Nat) (other : Nat) (exempt : Nat) := total=expert+other ∧ 2*expert>total ∧ exempt≤other

theorem minorityBound (total : Nat) (expert : Nat) (other : Nat) (exempt : Nat) : grouped total expert other exempt → 2*exempt<total := by
  unfold grouped at *
  grind

theorem nonemptyException (total : Nat) (expert : Nat) (other : Nat) (exempt : Nat) : grouped total expert other exempt → 0<exempt → 2≤expert ∧ 3≤total := by
  unfold grouped at *
  grind

end Talmud.MajorityAndPreoccupation
