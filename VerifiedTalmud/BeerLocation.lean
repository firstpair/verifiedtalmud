import VerifiedTalmud.Catalog

namespace Talmud.BeerLocation
open Catalog
set_option autoImplicit false

def distance (p : Person) (o h : Prop) := p=«rav-pappa» ∧ o ∨ p=«rav-achai» ∧ h

theorem strict (o h : Prop) (x : h → o) : (distance «rav-achai» o h → distance «rav-pappa» o h) ∧ (distance «rav-pappa» o h ∧ ¬distance «rav-achai» o h ↔ o ∧ ¬h) := by
  have distinct : «rav-pappa» ≠ «rav-achai» := by decide
  unfold distance at *
  grind

theorem common (o h : Prop) (x : h → o) : (distance «rav-pappa» o h ↔ distance «rav-achai» o h) ↔ (o → h) := by
  have distinct : «rav-pappa» ≠ «rav-achai» := by decide
  unfold distance at *
  grind

end Talmud.BeerLocation
