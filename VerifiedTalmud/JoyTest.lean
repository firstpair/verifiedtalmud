import VerifiedTalmud.Catalog

namespace Talmud.JoyTest
open Catalog
set_option autoImplicit false

def joy (p : Person) (b j f : Prop) := p=«rav-ashi» ∧ ((b → ¬j) ∧ (f → j))

theorem exclude (b j f : Prop) (x : joy «rav-ashi» b j f) (y : b) : ¬j ∧ ¬f := by
  unfold joy at *
  grind

theorem criterion (b j f : Prop) (x : joy «rav-ashi» b j f) (y : f) : j ∧ ¬b := by
  unfold joy at *
  grind

end Talmud.JoyTest
