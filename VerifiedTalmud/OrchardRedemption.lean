import VerifiedTalmud.Catalog

namespace Talmud.OrchardRedemption
open Catalog
set_option autoImplicit false

def valuation (p : Person) (a t r : Nat) := p=«rav-huna» ∧ (r=50*a+t)

theorem premium (a t r : Nat) (h : valuation «rav-huna» a t r) : (50*a<r ↔ 0<t) ∧ (50*a=r ↔ t=0) := by
  unfold valuation at *
  grind

theorem exchange (a b t u : Nat) (h : valuation «rav-huna» a t b) (k : valuation «rav-huna» (a+1) u b) : t=u+50 := by
  unfold valuation at *
  grind

end Talmud.OrchardRedemption
