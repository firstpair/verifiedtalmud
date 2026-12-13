import VerifiedTalmud.Catalog

namespace Talmud.TiberiasMarket
open Catalog
set_option autoImplicit false

def market (p : Person) (s q : Nat) := p=«rabbi-yochanan-b-napacha» ∧ q≤4*s

theorem afford (s q : Nat) (h : market «rabbi-yochanan-b-napacha» s q) (x : 0<q) : 0<s ∧ ¬market «rabbi-yochanan-b-napacha» 0 q := by
  unfold market at *
  grind

theorem increment (s q : Nat) (x : ¬market «rabbi-yochanan-b-napacha» s q) (k : market «rabbi-yochanan-b-napacha» (s+1) q) : 1≤q-4*s ∧ q-4*s≤4 := by
  unfold market at *
  grind

end Talmud.TiberiasMarket
