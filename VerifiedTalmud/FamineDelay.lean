import VerifiedTalmud.Catalog

namespace Talmud.FamineDelay
open Catalog
set_option autoImplicit false

def delay (p : Person) (l i f : Prop) := p=«rabbi-meir» ∧ ((l ∧ ¬f → i))

theorem infer (l i f : Prop) (x : delay «rabbi-meir» l i f) (y : l) (z : ¬i) : f ∧ ¬delay «rabbi-meir» l i False := by
  unfold delay at *
  grind

theorem converse (i f : Prop) (x : f) : delay «rabbi-meir» True i f ∧ delay «rabbi-meir» False i f := by
  unfold delay at *
  grind

end Talmud.FamineDelay
