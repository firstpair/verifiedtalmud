import VerifiedTalmud.Catalog

namespace Talmud.DryTreeExplanation
open Catalog
set_option autoImplicit false

def initial (p : Person) (r d : Prop) := p=«rav-yehudah-b-yechezkel» ∧ (d ↔ r)

theorem contrast (r u : Prop) (a : initial «rav-yehudah-b-yechezkel» r True) (b : initial «rav-yehudah-b-yechezkel» u False) : r ∧ ¬u ∧ ¬(r ↔ u) := by
  unfold initial at *
  grind

theorem challenge (r : Prop) (h : ¬r) : ¬initial «rav-yehudah-b-yechezkel» r True ∧ initial «rav-yehudah-b-yechezkel» r False := by
  unfold initial at *
  grind

end Talmud.DryTreeExplanation
