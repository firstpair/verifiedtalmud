import VerifiedTalmud.Catalog

namespace Talmud.CityOrigin
open Catalog
set_option autoImplicit false

def limit (p : Person) (s d : Nat) := p=«rabbi-yochanan-b-napacha» ∧ (s≤d ∧ d≤s+2000)

theorem comparison (s t d : Nat) (x : s≤t) (h : t≤d) : (limit «rabbi-yochanan-b-napacha» t d ∧ ¬limit «rabbi-yochanan-b-napacha» s d) ↔ s+2000<d ∧ d≤t+2000 := by
  unfold limit at *
  grind

theorem endpoint (s t : Nat) (x : s≤t) : limit «rabbi-yochanan-b-napacha» t (t+2000) ∧ (limit «rabbi-yochanan-b-napacha» s (t+2000) ↔ s=t) := by
  unfold limit at *
  grind

end Talmud.CityOrigin
