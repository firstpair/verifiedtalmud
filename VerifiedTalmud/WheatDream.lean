import VerifiedTalmud.Catalog

namespace Talmud.WheatDream
open Catalog

/- SOURCE: Jerusalem Talmud Maaser Sheni 4:6:10.
MODELING: Ishmael son of Yose interprets three dream images as successive stages in grain. Count stages in order without claiming the timing or truth of divination. -/

def orderRule (p : Person) (drip : Nat) (swell : Nat) (sprout : Nat) := p=«rabbi-yishmael-b-yose» ∧ drip<swell ∧ swell<sprout

theorem distinctStages (drip : Nat) (swell : Nat) (sprout : Nat) : orderRule «rabbi-yishmael-b-yose» drip swell sprout → drip+2≤sprout := by
  unfold orderRule at *
  grind

theorem intermediateLocation (drip : Nat) (swell : Nat) (sprout : Nat) : orderRule «rabbi-yishmael-b-yose» drip swell sprout → drip+2=sprout → swell=drip+1 := by
  unfold orderRule at *
  grind

end Talmud.WheatDream
