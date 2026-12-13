import VerifiedTalmud.Catalog

namespace Talmud.GardenAlternatives
open Catalog

/- SOURCE: Jerusalem Talmud Eruvin 2:5:1.
MODELING: Fix the stated garden dimensions. Use ten handbreadths as minimum for the wall and any of Judah ben Bava’s three alternatives. -/

def permitted (p : Person) (height : Nat) (hut : Prop) (dwelling : Prop) (nearby : Prop) := p=«rabbi-yehudah-b-bava» ∧ 10≤height ∧ (hut ∨ dwelling ∨ nearby)

theorem villageGain (height : Nat) (hut : Prop) (dwelling : Prop) : permitted «rabbi-yehudah-b-bava» height hut dwelling True ∧ ¬permitted «rabbi-yehudah-b-bava» height hut dwelling False ↔ 10≤height ∧ ¬hut ∧ ¬dwelling := by
  unfold permitted at *
  grind

theorem raisingWall (height : Nat) (hut : Prop) (dwelling : Prop) (nearby : Prop) : ¬permitted «rabbi-yehudah-b-bava» height hut dwelling nearby ∧ permitted «rabbi-yehudah-b-bava» (height+1) hut dwelling nearby ↔ height=9 ∧ (hut ∨ dwelling ∨ nearby) := by
  unfold permitted at *
  grind

end Talmud.GardenAlternatives
