import VerifiedTalmud.Catalog

namespace Talmud.PurchasedVines
open Catalog
set_option autoImplicit false

def acquisition (p : Person) (s b t : Nat) := p=«rabbi-yochanan-b-napacha» ∧ (s<b ∧ b≤t)

theorem owners (s b t : Nat) (x : acquisition «rabbi-yochanan-b-napacha» s b t) : s<t ∧ ¬acquisition «rabbi-yochanan-b-napacha» b s t ∧ acquisition «rabbi-yochanan-b-napacha» s (s+1) t := by
  unfold acquisition at *
  grind

theorem delay (s b t k : Nat) (x : acquisition «rabbi-yochanan-b-napacha» s b t) : (acquisition «rabbi-yochanan-b-napacha» s (b+k) t ↔ k≤t-b) ∧ (acquisition «rabbi-yochanan-b-napacha» (s+k) b t ↔ k<b-s) := by
  unfold acquisition at *
  grind

end Talmud.PurchasedVines
