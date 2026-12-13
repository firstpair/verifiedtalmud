import VerifiedTalmud.Catalog

namespace Talmud.CertainCooking
open Catalog

/- SOURCE: Jerusalem Talmud Maasrot 1:4:12.
MODELING: The response applies Zeira’s direct-fire criterion to definite cooking. Leave actual liability undecided. -/

def criterion (p : Person) (fire : Prop) (clear : Prop) := p=«rav-zera» ∧ (clear → fire)

def additional (clear : Prop) (liability : Prop) := liability → clear

theorem certaintyGap (fire : Prop) (clear : Prop) (liability : Prop) : criterion «rav-zera» fire clear → ¬fire → additional clear liability → ¬liability := by
  unfold criterion additional at *
  grind

theorem bridgeNeeded (fire : Prop) (clear : Prop) (liability : Prop) : criterion «rav-zera» fire clear → ¬fire → (¬additional clear liability ↔ liability) := by
  unfold criterion additional at *
  grind

end Talmud.CertainCooking
