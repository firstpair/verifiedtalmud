import VerifiedTalmud.Catalog

namespace Talmud.OrderAndCovering
open Catalog

/- SOURCE: Chullin 87b:3–5.
MODELING: Hold the visible appearance test fixed. Take Pappa's contrast to remove the order objection for covering, not as a universal obligation. -/

def altar (p : Person) (visible : Prop) (waterFirst : Prop) := p=«rabbi-yochanan-b-napacha» ∧ visible ∧ ¬waterFirst

def coverRule (p : Person) (visible : Prop) := p=«rav-pappa» ∧ visible

theorem singleDistinction (visible : Prop) (waterFirst : Prop) : ¬(altar «rabbi-yochanan-b-napacha» visible waterFirst ↔ coverRule «rav-pappa» visible) ↔ visible ∧ waterFirst := by
  unfold altar coverRule at *
  grind

theorem restoration (visible : Prop) : visible → ¬(altar «rabbi-yochanan-b-napacha» visible True ↔ altar «rabbi-yochanan-b-napacha» visible False) ∧ coverRule «rav-pappa» visible := by
  unfold altar coverRule at *
  grind

end Talmud.OrderAndCovering
