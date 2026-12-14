import VerifiedTalmud.Catalog

namespace Talmud.OverheadHour
open Catalog
set_option autoImplicit false

def span (l u : Nat) := (l+1=12 ∧ u=12+1)

theorem duration (l u : Nat) (x : span l u) : u-l=2 ∧ l<12 ∧ 12<u := by
  unfold span at *
  grind

theorem converse (l u : Nat) (k : l≤12) (a : 12≤u) : span l u ↔ (u-l=2 ∧ 12-l=u-12) := by
  unfold span at *
  grind

end Talmud.OverheadHour
