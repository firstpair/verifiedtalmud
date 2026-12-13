import VerifiedTalmud.Catalog

namespace Talmud.CockSale
open Catalog
set_option autoImplicit false

def exception (p : Person) (m d : Prop) := p=«rabbi-yehudah-b-ilai» ∧ (m ∨ ¬m ∧ d)

theorem boundary (m d : Prop) : (exception «rabbi-yehudah-b-ilai» m d ∧ ¬m) ↔ d ∧ ¬m := by
  unfold exception at *
  grind

theorem independence (m d : Prop) : (exception «rabbi-yehudah-b-ilai» m d ∧ ¬exception «rabbi-yehudah-b-ilai» m False) ↔ ¬m ∧ d := by
  unfold exception at *
  grind

end Talmud.CockSale
