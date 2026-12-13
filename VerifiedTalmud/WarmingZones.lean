import VerifiedTalmud.Catalog

namespace Talmud.WarmingZones
open Catalog
set_option autoImplicit false

def warm (p : Person) (x t : Nat) := p=«rav-zera» ∧ (x≤t)

theorem boundary (x y t : Nat) (h : warm «rav-zera» x t) (k : ¬warm «rav-zera» y t) : x<y ∧ x≤t ∧ t<y := by
  unfold warm at *
  grind

theorem margin (x t k : Nat) (x₀ : warm «rav-zera» x t) : ¬warm «rav-zera» (x+k) t ↔ t-x<k := by
  unfold warm at *
  grind

end Talmud.WarmingZones
