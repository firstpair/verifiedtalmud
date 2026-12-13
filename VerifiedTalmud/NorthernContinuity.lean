import VerifiedTalmud.Catalog

namespace Talmud.NorthernContinuity
open Catalog
set_option autoImplicit false

def assignment (p : Person) (n f s u : Prop) := p=«rabbi-elazar-b-shimon» ∧ ((n → f) ∧ (u → (f ↔ s)))

theorem conclusion (n f s u : Prop) (h : assignment «rabbi-elazar-b-shimon» n f s u) (a : n) (b : ¬s) : f ∧ ¬u := by
  unfold assignment at *
  grind

theorem independence : assignment «rabbi-elazar-b-shimon» True True False False ∧ assignment «rabbi-elazar-b-shimon» True True True False := by
  unfold assignment at *
  grind

end Talmud.NorthernContinuity
