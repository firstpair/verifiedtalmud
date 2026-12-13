import VerifiedTalmud.Catalog

namespace Talmud.AdmonAndHanan
open Catalog

/- SOURCE: Ketubot 104b:19.
MODELING: Admon gives seven matters and Hanan two. Count distinct matters conditionally on possible overlap between their lists. -/

def lists (p : Person) (first : Nat) (second : Nat) (total : Nat) (overlap : Nat) := p=«admon» ∧ first=7 ∧ second=2 ∧ overlap≤second ∧ total+overlap=first+second

theorem unionBounds (first : Nat) (second : Nat) (total : Nat) (overlap : Nat) : lists «admon» first second total overlap → 7≤total ∧ total≤9 := by
  unfold lists at *
  grind

theorem partialOverlap (first : Nat) (second : Nat) (total : Nat) (overlap : Nat) : lists «admon» first second total overlap → (7<total ∧ total<9 ↔ overlap=1) := by
  unfold lists at *
  grind

end Talmud.AdmonAndHanan
