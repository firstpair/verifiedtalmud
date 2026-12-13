import VerifiedTalmud.Catalog

namespace Talmud.DirectionalReading
open Catalog
set_option autoImplicit false

def direction (p : Person) (r n : Prop) := p=«rabbi-elazar-b-pedat» ∧ r ∧ ¬n ∨ p=«rabbi-yochanan-b-napacha» ∧ ¬r ∧ ¬n

theorem asymmetry (r n : Prop) : (direction «rabbi-elazar-b-pedat» r n ∨ direction «rabbi-yochanan-b-napacha» r n) ↔ ¬n := by
  have distinct : «rabbi-elazar-b-pedat» ≠ «rabbi-yochanan-b-napacha» := by decide
  unfold direction at *
  grind

theorem diagnosis (r n : Prop) (h : direction «rabbi-elazar-b-pedat» r n ∨ direction «rabbi-yochanan-b-napacha» r n) : (direction «rabbi-elazar-b-pedat» r n ↔ r) ∧ (direction «rabbi-yochanan-b-napacha» r n ↔ ¬r) := by
  have distinct : «rabbi-elazar-b-pedat» ≠ «rabbi-yochanan-b-napacha» := by decide
  unfold direction at *
  grind

end Talmud.DirectionalReading
