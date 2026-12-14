import VerifiedTalmud.Catalog

namespace Talmud.SpiceWoodObjection
open Catalog
set_option autoImplicit false

def challenge (p : Person) (a f h : Prop) := p=«rav-yehudah-b-yechezkel» ∧ ((a → ¬f) ∧ (h → f))

theorem distinguish (a f h : Prop) (x : challenge «rav-yehudah-b-yechezkel» a f h) (y : h) : ¬a ∧ f := by
  unfold challenge at *
  grind

theorem scope : challenge «rav-yehudah-b-yechezkel» False False False ∧ challenge «rav-yehudah-b-yechezkel» False True False ∧ ¬challenge «rav-yehudah-b-yechezkel» True True False := by
  unfold challenge at *
  grind

end Talmud.SpiceWoodObjection
