import VerifiedTalmud.Catalog

namespace Talmud.BreadGrainVows
open Catalog
set_option autoImplicit false

def comparison (p : Person) (g b t d : Prop) := p=«rabbi-meir» ∧ ((g → b ∧ t) ∧ (d ↔ g))

theorem transfer (g b t d : Prop) (x : comparison «rabbi-meir» g b t d) : (d → b ∧ t) ∧ ((¬b ∨ ¬t) → ¬d) := by
  unfold comparison at *
  grind

theorem limits : comparison «rabbi-meir» False True False False ∧ comparison «rabbi-meir» False False True False := by
  unfold comparison at *
  grind

end Talmud.BreadGrainVows
