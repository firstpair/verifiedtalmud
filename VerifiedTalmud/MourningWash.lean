import VerifiedTalmud.Catalog

namespace Talmud.MourningWash
open Catalog
set_option autoImplicit false

def laundry (p : Person) (s w d a : Prop) := p=«rav-chisda» ∧ ((a ↔ s ∧ w ∧ ¬d))

theorem detergent (s w d a : Prop) (x : laundry «rav-chisda» s w d a) (h : s) : (¬a ↔ ¬w ∨ d) := by
  unfold laundry at *
  grind

theorem schedule (s w d a : Prop) (x : laundry «rav-chisda» s w d a) : (laundry «rav-chisda» (¬s) w d a ↔ ¬w ∨ d) := by
  unfold laundry at *
  grind

end Talmud.MourningWash
