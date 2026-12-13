import VerifiedTalmud.Catalog

namespace Talmud.CountingCourtEntrances
open Catalog

/- SOURCE: Tamid 27a:12.
MODELING: Compare the enumerated entrances with the smaller count cited in the question. Use only the textual arithmetic of two lists and assume no duplicate entries within either list. -/

def totals (north : Nat) (south : Nat) (east : Nat) (listed : Nat) (distinct : Nat) := north=3 ∧ south=3 ∧ east=1 ∧ listed=5 ∧ distinct=north+south+east

theorem enumerationGap (north : Nat) (south : Nat) (east : Nat) (listed : Nat) (distinct : Nat) : totals north south east listed distinct → distinct=listed+2 ∧ listed<north+south := by
  unfold totals at *
  grind

theorem minimumOmissions (north : Nat) (south : Nat) (east : Nat) (listed : Nat) (distinct : Nat) : totals north south east listed distinct → ∀ common : Nat, common≤listed → 2≤distinct-common ∧ (distinct-common=2 ↔ common=listed) := by
  unfold totals at *
  grind

end Talmud.CountingCourtEntrances
