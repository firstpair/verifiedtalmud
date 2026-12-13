import VerifiedTalmud.Catalog

namespace Talmud.BoundaryAssent
open Catalog
set_option autoImplicit false

def consent (p : Person) (b k : Prop) := p=«rabbi-yehudah-b-ilai» ∧ (b → k)

theorem absent (b : Prop) : consent «rabbi-yehudah-b-ilai» b False ↔ ¬b := by
  unfold consent at *
  grind

theorem sensitive (b k : Prop) : (consent «rabbi-yehudah-b-ilai» False k ∧ ¬consent «rabbi-yehudah-b-ilai» b k) ↔ b ∧ ¬k := by
  unfold consent at *
  grind

end Talmud.BoundaryAssent
