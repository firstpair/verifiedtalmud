import VerifiedTalmud.Catalog

namespace Talmud.MidweekWords
open Catalog
set_option autoImplicit false

def form (p : Person) (m w r : Prop) := p=«rav-yehudah-b-yechezkel» ∧ ((m → r ∧ ¬w))

theorem objection (m w r : Prop) (x : form «rav-yehudah-b-yechezkel» m w r) (q : m) : ¬(r → w) ∧ ¬(w ↔ r) := by
  unfold form at *
  grind

theorem diagnosis (w r : Prop) : (¬form «rav-yehudah-b-yechezkel» True w r ∧ form «rav-yehudah-b-yechezkel» False w r) ↔ w ∨ ¬r := by
  unfold form at *
  grind

end Talmud.MidweekWords
