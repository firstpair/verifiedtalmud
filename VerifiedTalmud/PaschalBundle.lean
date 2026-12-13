import VerifiedTalmud.Catalog

namespace Talmud.PaschalBundle
open Catalog
set_option autoImplicit false

def outnumbered (p : Person) (a b : Nat) := p=«rabbi-yochanan-b-napacha» ∧ (a>b ∧ b>0)

theorem two (a : Nat) (x : 0<a) : outnumbered «rabbi-yochanan-b-napacha» (2*a) a ∧ ¬outnumbered «rabbi-yochanan-b-napacha» a a := by
  unfold outnumbered at *
  grind

theorem unequal (a b : Nat) (x : 0<b) : (outnumbered «rabbi-yochanan-b-napacha» (a+a) b ∧ ¬outnumbered «rabbi-yochanan-b-napacha» a b) ↔ a≤b ∧ b<2*a := by
  unfold outnumbered at *
  grind

end Talmud.PaschalBundle
