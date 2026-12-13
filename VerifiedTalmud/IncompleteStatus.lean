import VerifiedTalmud.Catalog

namespace Talmud.IncompleteStatus
open Catalog
set_option autoImplicit false

def parallel (p : Person) (s v : Prop) := p=«rava» ∧ v → s

theorem infer (s v : Prop) (x : parallel «rava» s v) (a : ¬s) : ¬v ∧ ¬parallel «rava» s True := by
  unfold parallel at *
  grind

theorem insufficient (s : Prop) : parallel «rava» s True ∧ parallel «rava» s False ↔ s := by
  unfold parallel at *
  grind

end Talmud.IncompleteStatus
