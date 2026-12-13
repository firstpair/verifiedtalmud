import VerifiedTalmud.Catalog

namespace Talmud.FirstHearing
open Catalog
set_option autoImplicit false

def heard (p : Person) (r : Nat) (s : Prop) := p=«rabbi-yochanan-b-napacha» ∧ (r=0 ∨ s)

theorem first (r : Nat) : heard «rabbi-yochanan-b-napacha» r False ∧ ¬heard «rabbi-yochanan-b-napacha» (r+1) False ↔ r=0 := by
  unfold heard at *
  grind

theorem later (r k : Nat) (s : Prop) (h : 0<r) : (heard «rabbi-yochanan-b-napacha» (r+k) s ↔ heard «rabbi-yochanan-b-napacha» r s) ∧ (heard «rabbi-yochanan-b-napacha» r s → s) := by
  unfold heard at *
  grind

end Talmud.FirstHearing
