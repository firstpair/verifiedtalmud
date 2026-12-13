import VerifiedTalmud.Catalog

namespace Talmud.ExiledPupil
open Catalog
set_option autoImplicit false

def follow (p : Person) (s e t : Prop) := p=«rav-zera» ∧ ((s ∧ e → t))

theorem teacher (s e t : Prop) (x : follow «rav-zera» s e t) (y : s) (z : ¬t) : ¬e := by
  unfold follow at *
  grind

theorem reach (s e t : Prop) (x : follow «rav-zera» s e t) (h : ¬t) (k : e) : ¬s ∧ follow «rav-zera» False e t := by
  unfold follow at *
  grind

end Talmud.ExiledPupil
