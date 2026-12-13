import VerifiedTalmud.Catalog

namespace Talmud.ComforterDeparture
open Catalog
set_option autoImplicit false

def seventh (p : Person) (d t : Nat) := p=«rav» ∧ (d≤t)

theorem later (d t u : Nat) (h : seventh «rav» d t) (x : t≤u) : seventh «rav» d u := by
  unfold seventh at *
  grind

theorem transition (d t : Nat) (x : 0<d) : (seventh «rav» d t ∧ ¬seventh «rav» d (t-1)) ↔ d=t := by
  unfold seventh at *
  grind

end Talmud.ComforterDeparture
