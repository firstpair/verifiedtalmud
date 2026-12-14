import VerifiedTalmud.Catalog

namespace Talmud.RecordedProphecy
open Catalog

/- SOURCE: Megillah 14a:10–11.
MODELING: Distinguish the population statement from the selective recording of prophecies. For this counting model partition prophets by whether any message was recorded. Use two hundred as the objection’s lower bound only. -/

def population (total : Nat) (exodus : Nat) (recorded : Nat) (unrecorded : Nat) := total=2*exodus ∧ recorded+unrecorded=total

theorem largeList (total : Nat) (exodus : Nat) (recorded : Nat) (unrecorded : Nat) : population total exodus recorded unrecorded → 200≤total → recorded<200 → 0<unrecorded ∧ 200-recorded≤unrecorded := by
  unfold population at *
  grind

theorem selectionImbalance (total : Nat) (exodus : Nat) (recorded : Nat) (unrecorded : Nat) : population total exodus recorded unrecorded → (recorded<unrecorded ↔ recorded<exodus) := by
  unfold population at *
  grind

end Talmud.RecordedProphecy
