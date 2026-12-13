import VerifiedTalmud.Catalog

namespace Talmud.FourthCorner
open Catalog
set_option autoImplicit false

def timely (p : Person) (c f : Nat) := p=«rav-huna» ∧ c≤f

theorem correct (c f k : Nat) (a : ¬timely «rav-huna» c f) : timely «rav-huna» c (f+k) ↔ c-f≤k := by
  unfold timely at *
  grind

theorem inversion (c f g : Nat) : ¬timely «rav-huna» c f ∧ timely «rav-huna» c g ↔ f<c ∧ c≤g := by
  unfold timely at *
  grind

end Talmud.FourthCorner
