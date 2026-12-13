import VerifiedTalmud.Catalog

namespace Talmud.WeeklyDelayCount
open Catalog

/- SOURCE: Menachot 65b:11–12.
MODELING: Yose son of Yehuda tests the interval against a constant fifty. Measure from the festival anchor and add a possible wait of zero to six days for a weekly alignment. -/

def interval (p : Person) (delay : Nat) (total : Nat) := p=«rabbi-yose-b-yehudah» ∧ delay≤6 ∧ total=50+delay

theorem beyondFifty (delay : Nat) (total : Nat) : interval «rabbi-yose-b-yehudah» delay total → (delay≠0 ↔ 51≤total ∧ total≤56) := by
  unfold interval at *
  grind

theorem uniqueSourceOfALongerCount (total : Nat) : 51≤total → total≤56 → (∃ d, interval «rabbi-yose-b-yehudah» d total ∧ 0<d ∧ ∀ e, interval «rabbi-yose-b-yehudah» e total → d=e) := by
  unfold interval
  intro h k
  exact ⟨total-50, by grind⟩

end Talmud.WeeklyDelayCount
