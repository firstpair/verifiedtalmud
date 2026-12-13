import VerifiedTalmud.Catalog

namespace Talmud.VisibleMeal
open Catalog
set_option autoImplicit false

def meal (p : Person) (m d v : Prop) := p=«abaye» ∧ ((m → ¬d) ∧ (d ∨ v))

theorem night (m d v : Prop) (x : meal «abaye» m d v) (h : m) : v ∧ ¬d ∧ ¬meal «abaye» m d False := by
  unfold meal at *
  grind

theorem projection (m v : Prop) : (meal «abaye» m True v ∨ meal «abaye» m False v) ↔ (m → v) := by
  unfold meal at *
  grind

end Talmud.VisibleMeal
