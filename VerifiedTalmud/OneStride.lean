import VerifiedTalmud.Catalog

namespace Talmud.OneStride
open Catalog
set_option autoImplicit false

def redeem (p : Person) (i : Prop) (d : Nat) := p=«rav-bivi» ∧ (i ∨ 0<d)

theorem distance (i : Prop) (d k : Nat) (x : 0<d) : redeem «rav-bivi» i d ∧ redeem «rav-bivi» i (d+k) := by
  unfold redeem at *
  grind

theorem change (i : Prop) (d : Nat) : ¬(redeem «rav-bivi» i d ↔ redeem «rav-bivi» (¬i) d) ↔ d=0 := by
  unfold redeem at *
  grind

end Talmud.OneStride
