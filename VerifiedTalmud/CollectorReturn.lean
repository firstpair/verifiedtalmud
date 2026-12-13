import VerifiedTalmud.Catalog

namespace Talmud.CollectorReturn
open Catalog
set_option autoImplicit false

def retained (p : Person) (s e t : Nat) := p=«rabbi-yochanan-b-napacha» ∧ (t<s ∨ e≤t)

theorem returning (s e t : Nat) : ¬ retained «rabbi-yochanan-b-napacha» s e t ↔ s≤t ∧ t<e := by
  unfold retained at *
  grind

theorem travel (s e t k : Nat) (x : retained «rabbi-yochanan-b-napacha» s e t) (h : s≤t) : retained «rabbi-yochanan-b-napacha» s e (t+k) ∧ e≤t := by
  unfold retained at *
  grind

end Talmud.CollectorReturn
