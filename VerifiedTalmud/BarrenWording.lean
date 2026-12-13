import VerifiedTalmud.Catalog

namespace Talmud.BarrenWording
open Catalog
set_option autoImplicit false

def reading (p : Person) (f l w : Prop) := p=«rav-ashi» ∧ ((f ∨ l) ∧ (l → ¬w))

theorem locate (f l w : Prop) (x : reading «rav-ashi» f l w) (a : w) : f ∧ ¬l := by
  unfold reading at *
  grind

theorem absence : reading «rav-ashi» True False False ∧ reading «rav-ashi» False True False := by
  unfold reading at *
  grind

end Talmud.BarrenWording
