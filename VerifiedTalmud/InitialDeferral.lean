import VerifiedTalmud.Catalog

namespace Talmud.InitialDeferral
open Catalog
set_option autoImplicit false

def triple (p : Person) (l i d : Prop) := p=«rav-huna-b-r-yehoshua» ∧ l ∧ i ∧ d

theorem shortfall (l i d : Prop) (x : l ∧ i) : ¬triple «rav-huna-b-r-yehoshua» l i d ↔ ¬d := by
  unfold triple at *
  grind

theorem independent (l i d : Prop) : triple «rav-huna-b-r-yehoshua» l i True ∧ triple «rav-huna-b-r-yehoshua» l True d ↔ triple «rav-huna-b-r-yehoshua» l i d := by
  unfold triple at *
  grind

end Talmud.InitialDeferral
