import VerifiedTalmud.Catalog

namespace Talmud.PressRentWitnesses
open Catalog
set_option autoImplicit false

def forms (p : Person) (m w o : Prop) := p=«rabbi-yochanan-b-napacha» ∧ (m ∧ ¬w ∧ ¬o)

theorem produce (m w o : Prop) (x : forms «rabbi-yochanan-b-napacha» m w o) : ¬(w ∨ o) ∧ ¬(m ↔ (w ∨ o)) := by
  unfold forms at *
  grind

theorem single (m w o : Prop) : ((m ∧ ¬w) ∧ ¬forms «rabbi-yochanan-b-napacha» m w o) ↔ m ∧ ¬w ∧ o := by
  unfold forms at *
  grind

end Talmud.PressRentWitnesses
