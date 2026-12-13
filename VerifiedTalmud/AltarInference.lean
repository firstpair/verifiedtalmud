import VerifiedTalmud.Catalog

namespace Talmud.AltarInference
open Catalog
set_option autoImplicit false

def access (p : Person) (f r : Prop) := p=«rabbi-yehudah-b-ilai» ∧ (¬f ∨ r)

theorem limit (f r : Prop) (x : access «rabbi-yehudah-b-ilai» f r) (h : f) : r ∧ ¬ access «rabbi-yehudah-b-ilai» f False := by
  unfold access at *
  grind

theorem distinguish (r : Prop) : (access «rabbi-yehudah-b-ilai» True r ∧ access «rabbi-yehudah-b-ilai» False r) ↔ r := by
  unfold access at *
  grind

end Talmud.AltarInference
