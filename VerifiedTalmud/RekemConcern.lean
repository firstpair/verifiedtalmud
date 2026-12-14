import VerifiedTalmud.Catalog

namespace Talmud.RekemConcern
open Catalog
set_option autoImplicit false

def contrast (p : Person) (r g u : Prop) := p=«rabbi-yehudah-b-ilai» ∧ ((r → u) ∧ (g → ¬u))

theorem scope (r g u : Prop) (x : contrast «rabbi-yehudah-b-ilai» r g u) : ¬(r ∧ g) ∧ (g → ¬r) := by
  unfold contrast at *
  grind

theorem limit : contrast «rabbi-yehudah-b-ilai» False False True ∧ contrast «rabbi-yehudah-b-ilai» False False False := by
  unfold contrast at *
  grind

end Talmud.RekemConcern
