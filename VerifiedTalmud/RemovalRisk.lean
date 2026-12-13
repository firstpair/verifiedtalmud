import VerifiedTalmud.Catalog

namespace Talmud.RemovalRisk
open Catalog
set_option autoImplicit false

def exception (p : Person) (m d a : Prop) := p=«rabbi-yochanan-b-napacha» ∧ ((a ↔ ¬m ∧ d))

theorem necessary (m d a : Prop) (h : exception «rabbi-yochanan-b-napacha» m d a) (x : a) : ¬m ∧ ¬(¬d ∨ m) := by
  unfold exception at *
  grind

theorem failure (d : Prop) : exception «rabbi-yochanan-b-napacha» True (¬d) False ∧ ¬exception «rabbi-yochanan-b-napacha» True d True := by
  unfold exception at *
  grind

end Talmud.RemovalRisk
