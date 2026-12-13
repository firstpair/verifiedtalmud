import VerifiedTalmud.Catalog

namespace Talmud.DoeLine
open Catalog
set_option autoImplicit false

def line (p : Person) (m l : Prop) := p=«rav-chisda» ∧ (m ↔ l)

theorem opposite (m l : Prop) (x : line «rav-chisda» m l) : line «rav-chisda» (¬m) (¬l) ∧ ¬line «rav-chisda» (¬m) l := by
  unfold line at *
  grind

theorem child (m l : Prop) (x : line «rav-chisda» m l) : (l ↔ ¬m) → False := by
  unfold line at *
  grind

end Talmud.DoeLine
