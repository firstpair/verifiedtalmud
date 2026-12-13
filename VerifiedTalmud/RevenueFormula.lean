import VerifiedTalmud.Catalog

namespace Talmud.RevenueFormula
open Catalog
set_option autoImplicit false

def revenue (p : Person) (f y : Prop) := p=«rabbi-yehudah-b-ilai» ∧ ((f → ¬y) ∧ (¬f → ¬y))

theorem uniform (f y : Prop) (h : revenue «rabbi-yehudah-b-ilai» f y) : ¬y ∧ revenue «rabbi-yehudah-b-ilai» (¬f) y := by
  unfold revenue at *
  grind

theorem disjoint (f : Prop) : ¬(∃ y : Prop, revenue «rabbi-yehudah-b-ilai» f y ∧ y) := by
  unfold revenue at *
  grind

end Talmud.RevenueFormula
