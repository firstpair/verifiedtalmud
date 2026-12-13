import VerifiedTalmud.Catalog

namespace Talmud.PropheticScope
open Catalog
set_option autoImplicit false

def scope (p : Person) (d s a : Prop) := p=«rabbi-yose-b-chanina» ∧ ((d → ¬s) ∧ a)

theorem separate (d s a : Prop) (x : scope «rabbi-yose-b-chanina» d s a) (q : d) : ¬(s ↔ a) ∧ ¬scope «rabbi-yose-b-chanina» d a s := by
  unfold scope at *
  grind

theorem unknown (d a : Prop) : (scope «rabbi-yose-b-chanina» d True a ∧ scope «rabbi-yose-b-chanina» d False a) ↔ ¬d ∧ a := by
  unfold scope at *
  grind

end Talmud.PropheticScope
