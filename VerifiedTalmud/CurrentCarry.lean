import VerifiedTalmud.Catalog

namespace Talmud.CurrentCarry
open Catalog
set_option autoImplicit false

def reading (p : Person) (c f : Prop) := p=«rabbi-yochanan-b-napacha» ∧ ((c → f) ∧ ¬f)

theorem present (c f : Prop) (x : reading «rabbi-yochanan-b-napacha» c f) : ¬c ∧ ¬reading «rabbi-yochanan-b-napacha» True f := by
  unfold reading at *
  grind

theorem ambiguity (c : Prop) : ((c → True) ∧ ¬reading «rabbi-yochanan-b-napacha» c True) ∧ (reading «rabbi-yochanan-b-napacha» c False ↔ ¬c) := by
  unfold reading at *
  grind

end Talmud.CurrentCarry
