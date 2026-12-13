import VerifiedTalmud.Catalog

namespace Talmud.PaidDocument
open Catalog
set_option autoImplicit false

def bar (p : Person) (r t : Prop) := p=«rabbi-yehoshua-b-levi» ∧ (r ∨ t)

theorem contrast (r t : Prop) : (bar «rabbi-yehoshua-b-levi» r t ∧ ¬t) ↔ r ∧ ¬t := by
  unfold bar at *
  grind

theorem cover (r t : Prop) (x : ¬bar «rabbi-yehoshua-b-levi» r t) : ¬r ∧ ¬t ∧ ¬bar «rabbi-yehoshua-b-levi» t r := by
  unfold bar at *
  grind

end Talmud.PaidDocument
