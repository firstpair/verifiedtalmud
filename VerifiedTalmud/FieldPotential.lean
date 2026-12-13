import VerifiedTalmud.Catalog

namespace Talmud.FieldPotential
open Catalog
set_option autoImplicit false

def ancestral (p : Person) (c f : Prop) := c ∨ (p=«rabbi-yehudah-b-ilai» ∨ p=«shimon-bar-yochai») ∧ f

theorem gap (c f : Prop) : (ancestral «rabbi-yehudah-b-ilai» c f ∧ ¬c) ↔ f ∧ ¬c := by
  have distinct : «rabbi-yehudah-b-ilai» ≠ «shimon-bar-yochai» := by decide
  unfold ancestral at *
  grind

theorem fixed (c f : Prop) (x : ancestral «shimon-bar-yochai» c f) (h : ¬c) : f ∧ ancestral «rabbi-yehudah-b-ilai» c f := by
  have distinct : «rabbi-yehudah-b-ilai» ≠ «shimon-bar-yochai» := by decide
  unfold ancestral at *
  grind

end Talmud.FieldPotential
