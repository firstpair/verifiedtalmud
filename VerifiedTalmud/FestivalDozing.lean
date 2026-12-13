import VerifiedTalmud.Catalog

namespace Talmud.FestivalDozing
open Catalog
set_option autoImplicit false

def possible (p : Person) (d : Nat) (s n : Prop) := p=«rabbi-yochanan-b-napacha» ∧ (3≤d → s ∨ n)

theorem dozing (d : Nat) (x : 3≤d) : (possible «rabbi-yochanan-b-napacha» d False False → False) ∧ possible «rabbi-yochanan-b-napacha» d False True := by
  unfold possible at *
  grind

theorem limit (d : Nat) : (¬possible «rabbi-yochanan-b-napacha» d False False ∧ possible «rabbi-yochanan-b-napacha» d False True) ↔ 3≤d := by
  unfold possible at *
  grind

end Talmud.FestivalDozing
