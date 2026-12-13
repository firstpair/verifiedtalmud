import VerifiedTalmud.Catalog

namespace Talmud.WitnessReading
open Catalog
set_option autoImplicit false

def witness (p : Person) (s r a : Prop) := p=«rav-huna» ∧ ((s → r ∧ a))

theorem objection (s r a : Prop) (x : witness «rav-huna» s r a) (h : ¬r ∨ ¬a) : ¬s ∧ witness «rav-huna» False r a := by
  unfold witness at *
  grind

theorem limit (r a : Prop) : (witness «rav-huna» True r a ∧ witness «rav-huna» False r a) ↔ r ∧ a := by
  unfold witness at *
  grind

end Talmud.WitnessReading
