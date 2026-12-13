import VerifiedTalmud.Catalog

namespace Talmud.TitheExchangeChain
open Catalog
set_option autoImplicit false

def attached (p : Person) (n s : Nat) := p=«rabbi-yochanan-b-napacha» ∧ (s=0 ∨ s=n)

theorem shared (n m s : Nat) (h : n<m) : (attached «rabbi-yochanan-b-napacha» n s ∧ attached «rabbi-yochanan-b-napacha» m s) ↔ s=0 := by
  unfold attached at *
  grind

theorem redemption (n m s : Nat) (h : n<m) : (attached «rabbi-yochanan-b-napacha» m s ∧ ¬ attached «rabbi-yochanan-b-napacha» n s) ↔ s=m := by
  unfold attached at *
  grind

end Talmud.TitheExchangeChain
