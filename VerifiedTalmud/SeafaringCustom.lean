import VerifiedTalmud.Catalog

namespace Talmud.SeafaringCustom
open Catalog
set_option autoImplicit false

def bar (p : Person) (c j b : Prop) := p=«rabbi-yehudah-b-ilai» ∧ ((b ↔ c ∨ j))

theorem independent (c b : Prop) (x : bar «rabbi-yehudah-b-ilai» c True b) : b ∧ bar «rabbi-yehudah-b-ilai» (¬c) True b := by
  unfold bar at *
  grind

theorem inference (j : Prop) : (bar «rabbi-yehudah-b-ilai» True j True ∧ bar «rabbi-yehudah-b-ilai» False j True) ↔ j := by
  unfold bar at *
  grind

end Talmud.SeafaringCustom
