import VerifiedTalmud.Catalog

namespace Talmud.StackedRemnants
open Catalog
set_option autoImplicit false

def movable (p : Person) (s a : Prop) := p=«rav-nachman-b-yaakov» ∧ (s ∧ ¬a)

theorem seating (s a : Prop) : (¬movable «rav-nachman-b-yaakov» s a ∧ s) ↔ s ∧ a := by
  unfold movable at *
  grind

theorem two (s a b t : Prop) : (movable «rav-nachman-b-yaakov» s a ∧ movable «rav-nachman-b-yaakov» b t) ↔ movable «rav-nachman-b-yaakov» (s ∧ b) (a ∨ t) := by
  unfold movable at *
  grind

end Talmud.StackedRemnants
