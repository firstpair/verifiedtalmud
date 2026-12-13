import VerifiedTalmud.Catalog

namespace Talmud.LandTransferOrder
open Catalog
set_option autoImplicit false

def sequence (p : Person) (g i : Nat) := p=«rabbi-yochanan-b-napacha» ∧ (g<i)

theorem window (g i : Nat) (h : sequence «rabbi-yochanan-b-napacha» g i) : g+1≤i ∧ ¬ sequence «rabbi-yochanan-b-napacha» i g := by
  unfold sequence at *
  grind

theorem transition (g i t : Nat) (x : sequence «rabbi-yochanan-b-napacha» g i) (y : g≤t) : (t<i ↔ t-g<i-g) ∧ (i≤t ↔ i-g≤t-g) := by
  unfold sequence at *
  grind

end Talmud.LandTransferOrder
