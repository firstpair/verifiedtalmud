import VerifiedTalmud.Catalog

namespace Talmud.LatticePouch
open Catalog
set_option autoImplicit false

def grounds (p : Person) (i a d f : Prop) := p=«rabbi-yannai» ∧ ((i → f) ∧ ((a ∧ d) → f))

theorem pouch (i a d : Prop) (x : ¬grounds «rabbi-yannai» i a d False) (h : ¬a ∨ ¬d) : i ∧ ¬grounds «rabbi-yannai» i False False False ∧ grounds «rabbi-yannai» False a d False := by
  unfold grounds at *
  grind

theorem overlap (i a d : Prop) : (¬grounds «rabbi-yannai» False a d False ∧ ¬grounds «rabbi-yannai» i False d False) ↔ i ∧ a ∧ d := by
  unfold grounds at *
  grind

end Talmud.LatticePouch
