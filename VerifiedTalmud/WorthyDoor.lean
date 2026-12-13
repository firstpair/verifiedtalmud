import VerifiedTalmud.Catalog

namespace Talmud.WorthyDoor
open Catalog
set_option autoImplicit false

def door (p : Person) (q m : Prop) := p=«rabbi-yochanan-b-napacha» ∧ (q ∧ ¬m)

theorem repair (q m : Prop) (h : door «rabbi-yochanan-b-napacha» q m) : ¬(q → m) ∧ ¬(m ↔ q) := by
  unfold door at *
  grind

theorem agreement (q m : Prop) (h : m → q) : ¬door «rabbi-yochanan-b-napacha» q m ↔ (q ↔ m) := by
  unfold door at *
  grind

end Talmud.WorthyDoor
