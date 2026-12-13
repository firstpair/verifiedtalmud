import VerifiedTalmud.Catalog

namespace Talmud.StrapMargin
open Catalog
set_option autoImplicit false

def strap (p : Person) (u t : Nat) := p=«rav-nachman-b-yaakov» ∧ (0<u ∧ t<u)

theorem slack (u t k : Nat) (x : strap «rav-nachman-b-yaakov» u t) : (strap «rav-nachman-b-yaakov» u (t+k) ↔ k<u-t) ∧ 0<u-t := by
  unfold strap at *
  grind

theorem repair (u t k : Nat) (h : 0<u) (q : u≤t) : (strap «rav-nachman-b-yaakov» u (t-k) ↔ t-u<k) ∧ ¬strap «rav-nachman-b-yaakov» u u := by
  unfold strap at *
  grind

end Talmud.StrapMargin
