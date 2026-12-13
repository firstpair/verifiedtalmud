import VerifiedTalmud.Catalog

namespace Talmud.SoleTrade
open Catalog
set_option autoImplicit false

def profession (p : Person) (d o e : Prop) := p=«rabbi-yehudah-b-ilai» ∧ ((d ∧ ¬o → e) ∧ (o → ¬e))

theorem test (d o e : Prop) (h : profession «rabbi-yehudah-b-ilai» d o e) (x : d) : (e ↔ ¬o) ∧ (¬e ↔ o) := by
  unfold profession at *
  grind

theorem scope (d o : Prop) : (profession «rabbi-yehudah-b-ilai» d o True ∧ profession «rabbi-yehudah-b-ilai» d o False) ↔ ¬d ∧ ¬o := by
  unfold profession at *
  grind

end Talmud.SoleTrade
