import VerifiedTalmud.Catalog

namespace Talmud.ImpurityIntercalation
open Catalog
set_option autoImplicit false

def objection (p : Person) (a n : Prop) := p=«rabbi-yehudah-b-ilai» ∧ (¬a ∨ n)

theorem distinguish (n : Prop) (h : objection «rabbi-yehudah-b-ilai» True n) : n ∧ objection «rabbi-yehudah-b-ilai» False n := by
  unfold objection at *
  grind

theorem inference (a n : Prop) (h : objection «rabbi-yehudah-b-ilai» a n) : (¬n → ¬a) ∧ (a → n) := by
  unfold objection at *
  grind

end Talmud.ImpurityIntercalation
