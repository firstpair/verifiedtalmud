import VerifiedTalmud.Catalog

namespace Talmud.BreadCapacity
open Catalog
set_option autoImplicit false

def bread (p : Person) (f w c : Prop) := p=«rabbi-yishmael-b-elisha» ∧ ((f ↔ c) ∧ (w → f))

theorem add (f w c : Prop) (h : bread «rabbi-yishmael-b-elisha» f w c) (a : f) (b : ¬w) : c ∧ ¬(c → w) := by
  unfold bread at *
  grind

theorem spoil (f w c : Prop) (h : bread «rabbi-yishmael-b-elisha» f w c) (x : ¬c) : ¬f ∧ ¬w := by
  unfold bread at *
  grind

end Talmud.BreadCapacity
