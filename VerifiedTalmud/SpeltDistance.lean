import VerifiedTalmud.Catalog

namespace Talmud.SpeltDistance
open Catalog
set_option autoImplicit false

def domain (p : Person) (h d : Nat) := p=«rabbi-abahu» ∧ (d≤h ∧ h≤d+4)

theorem nested (h d e : Nat) (x : domain «rabbi-abahu» h d) (y : e≤d) : domain «rabbi-abahu» h e ↔ h≤e+4 := by
  unfold domain at *
  grind

theorem span (h d e : Nat) (x : domain «rabbi-abahu» h d) (y : domain «rabbi-abahu» h e) : d≤e+4 ∧ e≤d+4 := by
  unfold domain at *
  grind

end Talmud.SpeltDistance
