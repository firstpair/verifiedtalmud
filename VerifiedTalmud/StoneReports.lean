import VerifiedTalmud.Catalog

namespace Talmud.StoneReports
open Catalog
set_option autoImplicit false

def external (p : Person) (w i h : Prop) := p=«rabbi-nehemiyah» ∧ (w ∧ ¬i ∧ (h ↔ w ∧ i))

theorem sound (w i h : Prop) (x : external «rabbi-nehemiyah» w i h) : ¬h ∧ ¬(w → h) := by
  unfold external at *
  grind

theorem location (w i h : Prop) (x : external «rabbi-nehemiyah» w i h) (f : Prop → Prop) (y : f i ↔ h) : ¬(f i ↔ w) := by
  unfold external at *
  grind

end Talmud.StoneReports
