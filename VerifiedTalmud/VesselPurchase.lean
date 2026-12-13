import VerifiedTalmud.Catalog

namespace Talmud.VesselPurchase
open Catalog
set_option autoImplicit false

def illustration (p : Person) (n : Nat) (s : Prop) := p=«rav-zera» ∧ 4≤n ∧ s

theorem minimum (n k : Nat) (s : Prop) (h : s) : illustration «rav-zera» (n+k) s ↔ 4-n≤k := by
  unfold illustration at *
  grind

theorem location (n : Nat) (s : Prop) (h : illustration «rav-zera» n s) (g : Prop) : (illustration «rav-zera» n s → g) ↔ g := by
  unfold illustration at *
  grind

end Talmud.VesselPurchase
