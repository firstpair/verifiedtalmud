import VerifiedTalmud.Catalog

namespace Talmud.CompositeBulk
open Catalog

/- SOURCE: Chullin 102b:5.
MODELING: Assume a part’s meat counts within the total meat, while other components also count toward its composite bulk. The example compares different measures. -/

def sample (total : Nat) (part : Nat) (other : Nat) (olive : Nat) := part≤total ∧ total<olive ∧ olive≤part+other

theorem necessarySupplement (total : Nat) (part : Nat) (other : Nat) (olive : Nat) : sample total part other olive → olive-total+(total-part)≤other := by
  unfold sample at *
  grind

theorem minimalCase (total : Nat) (part : Nat) (other : Nat) (olive : Nat) : sample total part other olive → other=1 → part=total ∧ total+1=olive := by
  unfold sample at *
  grind

end Talmud.CompositeBulk
