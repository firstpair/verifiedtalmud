import VerifiedTalmud.Catalog

namespace Talmud.LivingPriority
open Catalog
set_option autoImplicit false

def contrast (p : Person) (i d : Prop) := p=«king-david» ∧ (i ∧ ¬d)

theorem rank (i d : Prop) (x : contrast «king-david» i d) : ¬(i → d) ∧ ¬(i ↔ d) := by
  unfold contrast at *
  grind

theorem threshold (i d : Prop) (a b k : Nat) (h : contrast «king-david» i d) (y : a≤b) (z : i ↔ k≤a) : ¬(d ↔ k≤b) := by
  unfold contrast at *
  grind

end Talmud.LivingPriority
