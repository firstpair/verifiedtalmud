import VerifiedTalmud.Catalog

namespace Talmud.ClaimLimits
open Catalog

/- SOURCE: Jerusalem Talmud Yevamot 2:11:2.
MODELING: For Johanan’s reported dispute over two claimants use the English reading omitting the parenthesized negative אין. Distinguish removal after both already claimed from a claim first made after marriage. Simultaneous claims are outside the model. -/

def remove (p : Person) (rival marriage : Nat) := p=«rabbi-yochanan-b-napacha» ∧ rival<marriage

theorem shift (r m k : Nat) (a : r≠m) : ¬remove «rabbi-yochanan-b-napacha» r m ∧ remove «rabbi-yochanan-b-napacha» r (m+k) ↔ m<r ∧ r<m+k := by
  unfold remove at *
  grind

theorem reverseOrder (r m : Nat) (h : r≠m) : remove «rabbi-yochanan-b-napacha» r m ↔ ¬remove «rabbi-yochanan-b-napacha» m r := by
  unfold remove at *
  grind

end Talmud.ClaimLimits
