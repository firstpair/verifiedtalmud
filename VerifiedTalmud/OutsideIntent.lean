import VerifiedTalmud.Catalog

namespace Talmud.OutsideIntent
open Catalog
set_option autoImplicit false

def outside (p : Person) (a i : Prop) := p=«rabbi-yehoshua-b-levi» ∧ a ∧ i

theorem mixed (a i : Prop) (x : a ∨ i) : ¬outside «rabbi-yehoshua-b-levi» a i ↔ ¬(a ↔ i) := by
  unfold outside at *
  grind

theorem separate (a i : Prop) (h : a) : ¬outside «rabbi-yehoshua-b-levi» a i ↔ ¬i := by
  unfold outside at *
  grind

end Talmud.OutsideIntent
