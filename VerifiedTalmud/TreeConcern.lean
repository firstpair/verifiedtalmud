import VerifiedTalmud.Catalog

namespace Talmud.TreeConcern
open Catalog
set_option autoImplicit false

def analogy (e s d : Prop) := ((e ∨ s) ∧ (d → ¬e))

theorem selectRule (e s d : Prop) (h : analogy e s d) (x : d) : s ∧ ¬e := by
  unfold analogy at *
  grind

theorem force : analogy True False False ∧ analogy False True False := by
  unfold analogy at *
  grind

end Talmud.TreeConcern
