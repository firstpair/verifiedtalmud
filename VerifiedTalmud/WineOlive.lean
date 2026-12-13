import VerifiedTalmud.Catalog

namespace Talmud.WineOlive
open Catalog
set_option autoImplicit false

def severe (p : Person) (u v : Nat) := p=«rabbi-yochanan-b-napacha» ∧ (0<u ∧ u≤v)

theorem merge (u a b : Nat) (x : severe «rabbi-yochanan-b-napacha» u (a+b)) (y : ¬severe «rabbi-yochanan-b-napacha» u a) : 0<b ∧ u-a≤b := by
  unfold severe at *
  grind

theorem split (u : Nat) (x : 1<u) : ¬severe «rabbi-yochanan-b-napacha» u 1 ∧ ¬severe «rabbi-yochanan-b-napacha» u (u-1) ∧ severe «rabbi-yochanan-b-napacha» u (1+(u-1)) := by
  unfold severe at *
  grind

end Talmud.WineOlive
