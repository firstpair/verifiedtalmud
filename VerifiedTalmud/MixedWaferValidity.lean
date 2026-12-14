import VerifiedTalmud.Catalog

namespace Talmud.MixedWaferValidity
open Catalog
set_option autoImplicit false

def contrast (p : Person) (f v : Prop) := p=«rabbi-yehudah-b-ilai» ∧ (f≠v)

theorem fork (f v : Prop) (h : contrast «rabbi-yehudah-b-ilai» f v) : (f ↔ ¬v) ∧ (v ↔ ¬f) := by
  unfold contrast at *
  grind

theorem specified (f v : Prop) (h : contrast «rabbi-yehudah-b-ilai» f v) (k : f) : ¬v ∧ contrast «rabbi-yehudah-b-ilai» True False := by
  unfold contrast at *
  grind

end Talmud.MixedWaferValidity
