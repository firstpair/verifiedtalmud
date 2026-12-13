import VerifiedTalmud.Catalog

namespace Talmud.MarketPost
open Catalog
set_option autoImplicit false

def exempt (p : Person) (t s : Prop) := p=«rabbi-yehudah-b-ilai» ∧ (¬t ∧ ¬s)

theorem necessary (t s : Prop) (h : ¬exempt «rabbi-yehudah-b-ilai» t s) (k : ¬t) : s := by
  unfold exempt at *
  grind

theorem independent (t s : Prop) : exempt «rabbi-yehudah-b-ilai» t s ↔ exempt «rabbi-yehudah-b-ilai» t False ∧ exempt «rabbi-yehudah-b-ilai» False s := by
  unfold exempt at *
  grind

end Talmud.MarketPost
