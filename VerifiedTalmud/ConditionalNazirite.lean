import VerifiedTalmud.Catalog

namespace Talmud.ConditionalNazirite
open Catalog
set_option autoImplicit false

def permits (p : Person) (i c : Prop) := p=«rabbi-yehoshua-b-levi» ∧ i ∨ c

theorem contrast (i c : Prop) : permits «rabbi-yehoshua-b-levi» i c ∧ ¬i ↔ c ∧ ¬i := by
  unfold permits at *
  grind

theorem unique (i c : Prop) (a : ¬(i ∧ c)) (h : permits «rabbi-yehoshua-b-levi» i c) : (c ↔ ¬i) ∧ (i ↔ ¬c) := by
  unfold permits at *
  grind

end Talmud.ConditionalNazirite
