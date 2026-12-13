import VerifiedTalmud.Catalog

namespace Talmud.RulerWidth
open Catalog
set_option autoImplicit false

def reaches (p : Person) (u d : Nat) := p=«rabbi-yochanan-b-napacha» ∧ u≤d

theorem deficit (u d k : Nat) (h : d<u) : reaches «rabbi-yochanan-b-napacha» u (d+k) ↔ u-d≤k := by
  unfold reaches at *
  grind

theorem compare (u w d : Nat) (a : reaches «rabbi-yochanan-b-napacha» u d) (h : w<u) : w<d ∧ ¬reaches «rabbi-yochanan-b-napacha» u w := by
  unfold reaches at *
  grind

end Talmud.RulerWidth
