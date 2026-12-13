import VerifiedTalmud.Catalog

namespace Talmud.HumanExclusion
open Catalog
set_option autoImplicit false

def exception (p : Person) (h m b a : Prop) := p=«rav-sheshet» ∧ ((h → ¬m ∧ ¬b) ∧ (h → ¬a))

theorem block (h m b a : Prop) (x : exception «rav-sheshet» h m b a) (y : h) (z : h → m) : False := by
  unfold exception at *
  grind

theorem extra (h m b : Prop) (x : h) (y : ¬m ∧ ¬b) : exception «rav-sheshet» h m b False ∧ ¬exception «rav-sheshet» h m b True := by
  unfold exception at *
  grind

end Talmud.HumanExclusion
