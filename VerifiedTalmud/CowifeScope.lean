import VerifiedTalmud.Catalog

namespace Talmud.CowifeScope
open Catalog
set_option autoImplicit false

def scope (p : Person) (s d b : Prop) := p=«rabbi-yochanan-b-napacha» ∧ ((s → b) ∧ (d → ¬b))

theorem conflict (s d b : Prop) (x : scope «rabbi-yochanan-b-napacha» s d b) (h : s) : b ∧ ¬d := by
  unfold scope at *
  grind

theorem undecided (s d : Prop) : (scope «rabbi-yochanan-b-napacha» s d True ∧ scope «rabbi-yochanan-b-napacha» s d False) ↔ ¬s ∧ ¬d := by
  unfold scope at *
  grind

end Talmud.CowifeScope
