import VerifiedTalmud.Catalog

namespace Talmud.DesertAnalogy
open Catalog
set_option autoImplicit false

def extension (p : Person) (q s : Prop) := p=«rabbi-yehudah-b-ilai» ∧ (q ∧ s)

theorem scope (q : Prop) : (extension «rabbi-yehudah-b-ilai» q True ∧ ¬extension «rabbi-yehudah-b-ilai» q False) ↔ q := by
  unfold extension at *
  grind

theorem objection (q s : Prop) (h : q) (k : ¬extension «rabbi-yehudah-b-ilai» q s) : ¬s ∧ extension «rabbi-yehudah-b-ilai» q True := by
  unfold extension at *
  grind

end Talmud.DesertAnalogy
