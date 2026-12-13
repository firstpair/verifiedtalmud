import VerifiedTalmud.Catalog

namespace Talmud.MillstoneService
open Catalog
set_option autoImplicit false

def defense (p : Person) (sell store otherWork : Prop) :=
  p = «rav-avira» ∧ (sell ∨ store) ∧ ¬otherWork

theorem distinguish (s t w : Prop) : (defense «rav-avira» s t w ∧ ¬defense «rav-avira» False t w) ↔ s ∧ ¬t ∧ ¬w := by
  unfold defense at *
  grind

theorem effect (s t w : Prop) (h : s ∨ t) : ¬defense «rav-avira» s t w ↔ w := by
  unfold defense at *
  grind

end Talmud.MillstoneService
