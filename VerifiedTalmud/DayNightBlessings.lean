import VerifiedTalmud.Catalog

namespace Talmud.DayNightBlessings
open Catalog
set_option autoImplicit false

def paired (p : Person) (d n : Prop) := p=«rava» ∧ d ∧ n

theorem completion (d n : Prop) (h : d) : paired «rava» d n ↔ n := by
  unfold paired at *
  grind

theorem reverse (d n : Prop) (a : d ∨ n) : ¬paired «rava» d n ↔ (d ↔ ¬n) := by
  unfold paired at *
  grind

end Talmud.DayNightBlessings
