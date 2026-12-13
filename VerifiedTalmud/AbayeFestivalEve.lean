import VerifiedTalmud.Catalog

namespace Talmud.AbayeFestivalEve
open Catalog

/- SOURCE: Pesachim 58a:9–10.
MODELING: Use Abaye's assignment of the two festival-eve schedules to Rabbi Yishmael and Rabbi Akiva, without adjudicating later readings. Hours are arbitrary ticks on each day. -/

def weekdayRule (p : Person) (weekday : Nat) (sabbath : Nat) := p=«rabbi-yishmael-b-elisha» ∧ sabbath=weekday

def fridayRule (p : Person) (friday : Nat) (sabbath : Nat) := p=Person.akiva ∧ sabbath=friday

theorem detectionCondition (weekday : Nat) (friday : Nat) (sabbath : Nat) : weekdayRule «rabbi-yishmael-b-elisha» weekday sabbath → (fridayRule Person.akiva friday sabbath ↔ weekday=friday) := by
  unfold weekdayRule fridayRule at *
  grind

theorem intermediateTime (weekday : Nat) (friday : Nat) (sabbath : Nat) : friday<sabbath → sabbath<weekday → ¬(weekdayRule «rabbi-yishmael-b-elisha» weekday sabbath ∨ fridayRule Person.akiva friday sabbath) := by
  unfold weekdayRule fridayRule at *
  grind

end Talmud.AbayeFestivalEve
