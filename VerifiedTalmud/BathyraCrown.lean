import VerifiedTalmud.Catalog

namespace Talmud.BathyraCrown
open Catalog
set_option autoImplicit false

def comparison (p : Person) (k r : Prop) := (p=«jonathan1» ∧ k) ∨ (p=«rabbi-elazar-b-azaryah» ∧ r)

theorem limits (k r : Prop) (x : comparison «jonathan1» k r) (y : comparison «rabbi-elazar-b-azaryah» k r) : k ∧ r ∧ ¬(¬k ∧ ¬r) := by
  have distinct : «jonathan1» ≠ «rabbi-elazar-b-azaryah» := by decide
  unfold comparison at *
  grind

theorem difference (k r : Prop) : (comparison «jonathan1» k r ↔ comparison «rabbi-elazar-b-azaryah» k r) ↔ (k ↔ r) := by
  have distinct : «jonathan1» ≠ «rabbi-elazar-b-azaryah» := by decide
  unfold comparison at *
  grind

end Talmud.BathyraCrown
