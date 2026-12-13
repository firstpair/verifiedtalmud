import VerifiedTalmud.Catalog

namespace Talmud.WidowDeclaration
open Catalog
set_option autoImplicit false

def profit (speaker : Person) (d p : Prop) := speaker=«rabbi-yirmeyah» ∧ (d ↔ p)

theorem reject (d p u : Prop) (x : profit «rabbi-yirmeyah» d p) (a : u) : (¬d → ¬(p ↔ d ∨ u)) ∧ (d → ¬(p ↔ d ∧ ¬u)) := by
  unfold profit at *
  grind

theorem compare (d e p r : Prop) (x : profit «rabbi-yirmeyah» d p) (y : profit «rabbi-yirmeyah» e r) (h : ¬(p ↔ r)) : ¬(d ↔ e) ∧ ¬ profit «rabbi-yirmeyah» d r ∧ ¬ profit «rabbi-yirmeyah» e p := by
  unfold profit at *
  grind

end Talmud.WidowDeclaration
