import VerifiedTalmud.Catalog

namespace Talmud.SymbolicBoundary
open Catalog

/- SOURCE: Jerusalem Talmud Eruvin 1:9:6.
MODELING: Zeira’s analytical distinction contrasted with Abbahu’s warning against practical instruction. A mere roof edge is not a purpose-made symbolic fence. -/

def analysisCase (p : Person) (deliberate : Prop) (edge : Prop) := p=«rav-zera» ∧ deliberate ∧ ¬edge

def withinLimit (p : Person) (deliberate : Prop) (edge : Prop) (teaching : Prop) := p=«rabbi-abahu» ∧ (deliberate ∧ ¬edge → ¬teaching)

theorem levelOfUse (deliberate : Prop) (edge : Prop) (teaching : Prop) : analysisCase «rav-zera» deliberate edge → (withinLimit «rabbi-abahu» deliberate edge teaching ↔ ¬teaching) := by
  unfold analysisCase withinLimit at *
  grind

theorem conflictTest (deliberate : Prop) (edge : Prop) (teaching : Prop) : ¬withinLimit «rabbi-abahu» deliberate edge teaching ↔ analysisCase «rav-zera» deliberate edge ∧ teaching := by
  unfold analysisCase withinLimit at *
  grind

end Talmud.SymbolicBoundary
