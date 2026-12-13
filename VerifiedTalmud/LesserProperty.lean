import VerifiedTalmud.Catalog

namespace Talmud.LesserProperty
open Catalog
set_option autoImplicit false

def scope (p : Person) (z f r : Prop) := p=«shimon-b-azzai» ∧ ((¬r ∧ z) ∨ (r ∧ f))

theorem exclusive (z f : Prop) (a : ¬(z ∧ f)) : ¬(scope «shimon-b-azzai» z f False ∧ scope «shimon-b-azzai» z f True) := by
  unfold scope at *
  grind

theorem agreement (z f : Prop) (h : ¬(z ∧ f)) : (scope «shimon-b-azzai» z f True ↔ scope «shimon-b-azzai» z f False) ↔ ¬z ∧ ¬f := by
  unfold scope at *
  grind

end Talmud.LesserProperty
