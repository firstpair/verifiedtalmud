import VerifiedTalmud.Catalog

namespace Talmud.WineFlavorNames
open Catalog
set_option autoImplicit false

def grapes (p : Person) (n f u : Prop) := (p=«abaye» ∧ (u ↔ n ∨ f)) ∨ (p=«rava» ∧ (u ↔ f))

theorem split (n f u v : Prop) (x : grapes «abaye» n f u) (y : grapes «rava» n f v) : (¬(u ↔ v) ↔ n ∧ ¬f) ∧ (v → u) := by
  have distinct : «abaye» ≠ «rava» := by decide
  unfold grapes at *
  grind

theorem unknown (n f u : Prop) (x : grapes «abaye» n f u ∨ grapes «rava» n f u) (k : u ∧ ¬f) : n ∧ grapes «abaye» n f u ∧ ¬grapes «rava» n f u := by
  have distinct : «abaye» ≠ «rava» := by decide
  unfold grapes at *
  grind

end Talmud.WineFlavorNames
