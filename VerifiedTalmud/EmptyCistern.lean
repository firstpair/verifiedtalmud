import VerifiedTalmud.Catalog

namespace Talmud.EmptyCistern
open Catalog
set_option autoImplicit false

def reading (p : Person) (w s c : Prop) := p=«rabbi-natan-b-manyumi» ∧ (¬w ∧ s ∧ c)

theorem literal (w s c : Prop) (x : reading «rabbi-natan-b-manyumi» w s c) : ¬(¬w → ¬s ∧ ¬c) ∧ ¬(w ∨ ¬s) := by
  unfold reading at *
  grind

theorem redundancy (w s c : Prop) : ((¬w ∧ ¬s ∧ ¬c) ∨ reading «rabbi-natan-b-manyumi» w s c) ↔ ¬w ∧ (s ↔ c) := by
  unfold reading at *
  grind

end Talmud.EmptyCistern
