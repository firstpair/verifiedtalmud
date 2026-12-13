import VerifiedTalmud.Catalog

namespace Talmud.GarmentPriest
open Catalog
set_option autoImplicit false

def contrast (p : Person) (a g : Prop) := p=«rabbi-meir» ∧ (a ∧ g)

theorem challenge (a g : Prop) (x : contrast «rabbi-meir» a g) : ¬(a ↔ ¬g) ∧ (a ↔ g) := by
  unfold contrast at *
  grind

theorem difference (a g : Prop) (x : a) : ¬contrast «rabbi-meir» a g ↔ ¬g := by
  unfold contrast at *
  grind

end Talmud.GarmentPriest
