import VerifiedTalmud.Catalog

namespace Talmud.KoyWholeGift
open Catalog
set_option autoImplicit false

def reading (p : Person) (h g : Nat) := p=«rabbi-yochanan-b-napacha» ∧ (g=2*h)

theorem gap (h g : Nat) (h1 : reading «rabbi-yochanan-b-napacha» h g) (a : 0<h) : h<g ∧ g-h=h := by
  unfold reading at *
  grind

theorem combined (h g a b : Nat) (x : reading «rabbi-yochanan-b-napacha» h g) (y : reading «rabbi-yochanan-b-napacha» a b) (z : h+a>0) : g+b>h+a ∧ g+b=2*(h+a) := by
  unfold reading at *
  grind

end Talmud.KoyWholeGift
