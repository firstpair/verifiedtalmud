import VerifiedTalmud.Catalog

namespace Talmud.DrippingFlour
open Catalog
set_option autoImplicit false

def stream (p : Person) (a b g : Nat) := p=«rav-pappa» ∧ a≤g ∧ b≤g

theorem merge (a b g : Nat) : stream «rav-pappa» a b g ↔ max a b≤g := by
  unfold stream at *
  grind

theorem extend (a b g k : Nat) (h : stream «rav-pappa» a b g) : stream «rav-pappa» (a+k) b g ↔ k≤g-a := by
  unfold stream at *
  grind

end Talmud.DrippingFlour
