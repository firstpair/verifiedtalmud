import VerifiedTalmud.Catalog

namespace Talmud.DishSeparation
open Catalog
set_option autoImplicit false

def charge (p : Person) (d : Prop) (n : Nat) := p=«rabbi-yehoshua-b-hananyah» ∧ ((d → n=2) ∧ (¬d → n=1))

theorem distinguish (d : Prop) (n : Nat) (h : charge «rabbi-yehoshua-b-hananyah» d n) : n>1 ↔ d := by
  unfold charge at *
  grind

theorem increment (a b : Nat) (h : charge «rabbi-yehoshua-b-hananyah» True a) (k : charge «rabbi-yehoshua-b-hananyah» False b) : a=b+1 ∧ a=2*b := by
  unfold charge at *
  grind

end Talmud.DishSeparation
