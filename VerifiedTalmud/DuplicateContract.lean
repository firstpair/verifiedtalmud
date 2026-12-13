import VerifiedTalmud.Catalog

namespace Talmud.DuplicateContract
open Catalog
set_option autoImplicit false

def explain (p : Person) (f h d : Prop) := p=«abaye» ∧ (f ∨ h ∧ ¬d)

theorem alternative (h d : Prop) : explain «abaye» False h d ↔ h ∧ ¬d := by
  unfold explain at *
  grind

theorem force (f h d : Prop) (a : explain «abaye» f h d) : (d → f) ∧ (¬f → ¬d ∧ h) := by
  unfold explain at *
  grind

end Talmud.DuplicateContract
