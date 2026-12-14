import VerifiedTalmud.Catalog

namespace Talmud.InstructionTribalScope
open Catalog
set_option autoImplicit false

def claim (p : Person) (l i j h : Prop) := p=«rava» ∧ ((h → l ∨ i) ∧ (j → ¬l ∧ ¬i))

theorem exclude (l i j h : Prop) (x : claim «rava» l i j h) (y : j) : ¬h ∧ ¬(j → h) := by
  unfold claim at *
  grind

theorem converse : claim «rava» True False False False ∧ claim «rava» True False False True := by
  unfold claim at *
  grind

end Talmud.InstructionTribalScope
