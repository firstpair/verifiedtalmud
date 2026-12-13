import VerifiedTalmud.Catalog

namespace Talmud.RivalDenial
open Catalog
set_option autoImplicit false

def contradiction (p : Person) (n d c : Prop) := p=«rabbi-yochanan-b-napacha» ∧ ((c ↔ ¬n ∧ d))

theorem denial (d c : Prop) (x : contradiction «rabbi-yochanan-b-napacha» True d c) : ¬c ∧ contradiction «rabbi-yochanan-b-napacha» True (¬d) c := by
  unfold contradiction at *
  grind

theorem change (d : Prop) : (contradiction «rabbi-yochanan-b-napacha» True d False ∧ contradiction «rabbi-yochanan-b-napacha» False d True) ↔ d := by
  unfold contradiction at *
  grind

end Talmud.RivalDenial
