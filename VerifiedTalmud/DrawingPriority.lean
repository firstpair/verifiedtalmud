import VerifiedTalmud.Catalog

namespace Talmud.DrawingPriority
open Catalog
set_option autoImplicit false

def indispensable (p : Person) (d a : Prop) := p=«rabbi-yannai» ∧ (d ∧ ¬a)

theorem reverse (d a : Prop) (h : indispensable «rabbi-yannai» d a) : ¬(d → a) ∧ ¬indispensable «rabbi-yannai» a d := by
  unfold indispensable at *
  grind

theorem challenge (d a : Prop) (v : Prop) (x : indispensable «rabbi-yannai» d a) (y : v → ¬d) : ¬v ∧ ¬(¬a → v) := by
  unfold indispensable at *
  grind

end Talmud.DrawingPriority
