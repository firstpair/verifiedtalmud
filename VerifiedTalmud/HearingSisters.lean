import VerifiedTalmud.Catalog

namespace Talmud.HearingSisters
open Catalog

/- SOURCE: Jerusalem Talmud Yevamot 14:4:1.
MODELING: Count distinct cases in which the surviving hearing brother was married to the hearing sister or to the other sister. The latter require both a writ and a release. -/

def hearingSisters (total : Nat) (first : Nat) (other : Nat) (writs : Nat) (releases : Nat) := total=first+other ∧ writs=other ∧ releases=other

theorem criterion (total : Nat) (first : Nat) (other : Nat) (writs : Nat) (releases : Nat) (h : hearingSisters total first other writs releases) : writs=releases ∧ writs=total-first := by
  unfold hearingSisters at *
  grind

theorem consequence (total : Nat) (first : Nat) (other : Nat) (writs : Nat) (releases : Nat) (h : hearingSisters total first other writs releases) : 2*total-(writs+releases)=2*first := by
  unfold hearingSisters at *
  grind

end Talmud.HearingSisters
