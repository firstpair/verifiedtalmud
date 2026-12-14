import VerifiedTalmud.Catalog

namespace Talmud.CongregationalInvitation
open Catalog
set_option autoImplicit false

def charge (p : Person) (n w i : Prop) := p=«rabbi-yochanan-b-napacha» ∧ ((i → n ∧ w))

theorem incomplete (n w i : Prop) (x : charge «rabbi-yochanan-b-napacha» n w i) (h : ¬n ∨ ¬w) : ¬i := by
  unfold charge at *
  grind

theorem bare (n w : Prop) : (charge «rabbi-yochanan-b-napacha» n w False ∧ ¬charge «rabbi-yochanan-b-napacha» n w True ↔ ¬n ∨ ¬w) := by
  unfold charge at *
  grind

end Talmud.CongregationalInvitation
