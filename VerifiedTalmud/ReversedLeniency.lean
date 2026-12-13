import VerifiedTalmud.Catalog

namespace Talmud.ReversedLeniency
open Catalog
set_option autoImplicit false

def pattern (p : Person) (h j r t : Prop) := p=«rabbi-yehudah-b-ilai» ∧ (h ∧ ¬j ∧ ¬r ∧ t)

theorem bothFail (h j r t : Prop) (x : pattern «rabbi-yehudah-b-ilai» h j r t) : ¬(h → r) ∧ ¬(t → j) := by
  unfold pattern at *
  grind

theorem localOrder (h j r t : Prop) (x : pattern «rabbi-yehudah-b-ilai» h j r t) : ¬((r → h) ↔ (t → j)) ∧ ¬((h → r) ↔ (j → t)) := by
  unfold pattern at *
  grind

end Talmud.ReversedLeniency
