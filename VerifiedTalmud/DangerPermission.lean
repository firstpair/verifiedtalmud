import VerifiedTalmud.Catalog

namespace Talmud.DangerPermission
open Catalog
set_option autoImplicit false

def permitted (p : Person) (d a e : Prop) := p=«rabbi-yose-b-chanina» ∧ ((d → a) ∧ (a → e))

theorem danger (d a e : Prop) (x : permitted «rabbi-yose-b-chanina» d a e) (q : d) : e ∧ ¬permitted «rabbi-yose-b-chanina» d False e := by
  unfold permitted at *
  grind

theorem converse (d e : Prop) : (permitted «rabbi-yose-b-chanina» d True e ∧ permitted «rabbi-yose-b-chanina» d False e) ↔ ¬d ∧ e := by
  unfold permitted at *
  grind

end Talmud.DangerPermission
