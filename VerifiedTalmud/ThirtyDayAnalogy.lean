import VerifiedTalmud.Catalog

namespace Talmud.ThirtyDayAnalogy
open Catalog

/- SOURCE: Kiddushin 19b:7–10.
MODELING: Yose son of Judah is linked to the thirty-day analogy. Test an intervening betrothal strictly after the first declaration and before the deferred date. -/

def thirtyDayAnalogy (p : Person) (start : Nat) (second : Nat) := p=«rabbi-yose-b-yehudah» ∧ (start<second ∧ second<start+30)

theorem criterion (start : Nat) (second : Nat) : thirtyDayAnalogy «rabbi-yose-b-yehudah» start second ↔ 1≤second-start ∧ second-start≤29 := by
  unfold thirtyDayAnalogy at *
  grind

theorem consequence (start : Nat) (second : Nat) : thirtyDayAnalogy «rabbi-yose-b-yehudah» start second ∧ ¬thirtyDayAnalogy «rabbi-yose-b-yehudah» start (second+1) ↔ second=start+29 := by
  unfold thirtyDayAnalogy at *
  grind

end Talmud.ThirtyDayAnalogy
