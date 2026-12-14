import VerifiedTalmud.Catalog

namespace Talmud.VesselSide
open Catalog

/- SOURCE: Yoma 48a:1.
MODELING: Reconstruct both branches of Pappa’s unresolved question about flour on a vessel wall. Proper placement entails location inside. -/

def location (p : Person) (withinVessel : Prop) (accepted : Prop) := p=«rav-pappa» ∧ (accepted ↔ withinVessel)

def placement (p : Person) (proper : Prop) (accepted : Prop) := p=«rav-pappa» ∧ (accepted ↔ proper)

theorem informativePosition (withinVessel : Prop) (proper : Prop) (accepted : Prop) : (proper → withinVessel) → accepted → (location «rav-pappa» withinVessel accepted ∧ ¬placement «rav-pappa» proper accepted ↔ withinVessel ∧ ¬proper) := by
  unfold location placement at *
  grind

theorem agreedNegatives (withinVessel : Prop) (proper : Prop) (accepted : Prop) : (proper → withinVessel) → ¬accepted → (location «rav-pappa» withinVessel accepted ∧ placement «rav-pappa» proper accepted ↔ ¬withinVessel) := by
  unfold location placement at *
  grind

end Talmud.VesselSide
