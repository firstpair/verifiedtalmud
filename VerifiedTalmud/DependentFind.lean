import VerifiedTalmud.Catalog

namespace Talmud.DependentFind
open Catalog
set_option autoImplicit false

def find (p : Person) (d f : Prop) := p=«rabbi-yochanan-b-napacha» ∧ ((d → f) ∧ (¬d → ¬f))

theorem change (d f g : Prop) (h : find «rabbi-yochanan-b-napacha» d f) (k : find «rabbi-yochanan-b-napacha» (¬d) g) : (f ↔ ¬g) ∧ (f ∨ g) := by
  unfold find at *
  grind

theorem same (d a b c : Prop) (h : find «rabbi-yochanan-b-napacha» d a) (k : find «rabbi-yochanan-b-napacha» b c) : (a ↔ c) ↔ (d ↔ b) := by
  unfold find at *
  grind

end Talmud.DependentFind
