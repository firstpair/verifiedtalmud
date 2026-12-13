import VerifiedTalmud.Catalog

namespace Talmud.PouringVessel
open Catalog
set_option autoImplicit false

def vessel (p : Person) (k r : Nat) := p=«rav-nachman-b-yaakov» ∧ 9*k+r=240 ∧ r<9

theorem comparison (k r : Nat) (h : vessel «rav-nachman-b-yaakov» k r) : k=26 ∧ r=6 := by
  unfold vessel at *
  grind

theorem ceiling (k r n : Nat) (h : vessel «rav-nachman-b-yaakov» k r) : (9*n≥240 ↔ k<n) ∧ 9*(k+1)-240=3 := by
  unfold vessel at *
  grind

end Talmud.PouringVessel
