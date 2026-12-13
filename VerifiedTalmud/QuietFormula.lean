import VerifiedTalmud.Catalog

namespace Talmud.QuietFormula
open Catalog
set_option autoImplicit false

def practice (p : Person) (c r a : Prop) := p=«rabbi-abahu» ∧ (r ∧ (c ↔ a))

theorem change (r a c : Prop) (x : practice «rabbi-abahu» c r a) : (¬ practice «rabbi-abahu» (¬c) r a) ∧ practice «rabbi-abahu» (¬c) r (¬a) := by
  unfold practice at *
  grind

theorem twoPlaces (c r a s b : Prop) (x : practice «rabbi-abahu» c r a) (y : practice «rabbi-abahu» (¬c) s b) : (r ↔ s) ∧ (a ↔ ¬b) ∧ (r ∧ s) := by
  unfold practice at *
  grind

end Talmud.QuietFormula
