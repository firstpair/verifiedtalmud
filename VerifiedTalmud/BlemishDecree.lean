import VerifiedTalmud.Catalog

namespace Talmud.BlemishDecree
open Catalog
set_option autoImplicit false

def grounds (p : Person) (c f m : Prop) := p=«rabbi-yochanan-b-napacha» ∧ ((m → f) ∧ (f → c))

theorem origin (c f m : Prop) (h : grounds «rabbi-yochanan-b-napacha» c f m) : (m → c) ∧ (¬c → ¬f ∧ ¬m) := by
  unfold grounds at *
  grind

theorem limits (c : Prop) : grounds «rabbi-yochanan-b-napacha» c c False ∧ (grounds «rabbi-yochanan-b-napacha» c True False ↔ c) := by
  unfold grounds at *
  grind

end Talmud.BlemishDecree
