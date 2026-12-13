import VerifiedTalmud.Catalog

namespace Talmud.ShipHeight
open Catalog
set_option autoImplicit false

def ship (p : Person) (d h : Nat) := p=«rabbi-yehudah-b-ilai» ∧ (10≤d ∧ h<10)

theorem asymmetric (d h : Nat) (x : ship «rabbi-yehudah-b-ilai» d h) : h<d ∧ ¬ship «rabbi-yehudah-b-ilai» h d := by
  unfold ship at *
  grind

theorem shift (d h k : Nat) (x : ship «rabbi-yehudah-b-ilai» d h) : ship «rabbi-yehudah-b-ilai» (d-k) (h+k) ↔ k≤d-10 ∧ k<10-h := by
  unfold ship at *
  grind

end Talmud.ShipHeight
