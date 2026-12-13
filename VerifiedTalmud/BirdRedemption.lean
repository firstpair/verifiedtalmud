import VerifiedTalmud.Catalog

namespace Talmud.BirdRedemption
open Catalog
set_option autoImplicit false

def valueOnly (p : Person) (d r v : Prop) := p=«rav-zera» ∧ ((¬d ∧ ¬r → v))

theorem blocked (d r : Prop) (x : valueOnly «rav-zera» d r False) (y : ¬d) : r ∧ ¬valueOnly «rav-zera» d False False := by
  unfold valueOnly at *
  grind

theorem application (v : Prop) (x : valueOnly «rav-zera» False False v) : v ∧ valueOnly «rav-zera» True False v ∧ valueOnly «rav-zera» False True v := by
  unfold valueOnly at *
  grind

end Talmud.BirdRedemption
