import VerifiedTalmud.Catalog

namespace Talmud.LocalFence
open Catalog
set_option autoImplicit false

def localRule (p : Person) (f t g : Prop) := p=«rav» ∧ (f ∨ t ∨ g)

theorem fence (f t g : Prop) (h : localRule «rav» f t g) (x : ¬f) (k : ¬t) : g ∧ ¬localRule «rav» f t False := by
  unfold localRule at *
  grind

theorem transfer (f t : Prop) : (localRule «rav» f t True ∧ ¬localRule «rav» f t False) ↔ ¬f ∧ ¬t := by
  unfold localRule at *
  grind

end Talmud.LocalFence
