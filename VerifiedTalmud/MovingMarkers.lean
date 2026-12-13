import VerifiedTalmud.Catalog

namespace Talmud.MovingMarkers
open Catalog

/- SOURCE: Jerusalem Talmud Shekalim 1:1:14.
MODELING: Test the reason given in the teaching transmitted by Rabbi Ila for using a fixed marking stone. Use one coordinate for the intended warning site, not the exact impurity source. -/

def marker (p : Person) (original : Nat) (now : Nat) (point : Nat) (fixedStone : Prop) := p=«rabbi-ila-jerusalem» ∧ original=point ∧ (fixedStone → now=original)

theorem displacedWarning (original : Nat) (now : Nat) (point : Nat) (fixedStone : Prop) : marker «rabbi-ila-jerusalem» original now point fixedStone → now≠point → ¬fixedStone ∧ now≠original := by
  unfold marker at *
  grind

theorem residualDistance (original : Nat) (now : Nat) (point : Nat) (fixedStone : Prop) : marker «rabbi-ila-jerusalem» original now point fixedStone → point<now → now-point=now-original ∧ 0<now-original := by
  unfold marker at *
  grind

end Talmud.MovingMarkers
