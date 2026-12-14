import VerifiedTalmud.Catalog

namespace Talmud.UnassignedSeverity
open Catalog
set_option autoImplicit false

def reports (p : Person) (j y r e : Prop) := p=«rabbi-yonah» ∧ ((j ↔ ¬y) ∧ ¬r ∧ e)

theorem boundary (j y r e : Prop) (x : reports «rabbi-yonah» j y r e) : (j ∨ y) ∧ ¬(j ∧ y) ∧ (¬r ∧ e) := by
  unfold reports at *
  grind

theorem ambiguity (j y r e : Prop) (x : reports «rabbi-yonah» j y r e) : reports «rabbi-yonah» y j r e ∧ ¬reports «rabbi-yonah» j j r e := by
  unfold reports at *
  grind

end Talmud.UnassignedSeverity
