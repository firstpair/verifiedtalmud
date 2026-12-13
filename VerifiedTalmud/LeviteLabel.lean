import VerifiedTalmud.Catalog

namespace Talmud.LeviteLabel
open Catalog
set_option autoImplicit false

def usage (p : Person) (n l : Prop) := p=«rabbi-yehoshua-b-levi» ∧ (n ∨ l)

theorem counterexample (n l : Prop) (h : usage «rabbi-yehoshua-b-levi» n l) (k : ¬n) : l ∧ ¬(usage «rabbi-yehoshua-b-levi» n l → n) := by
  unfold usage at *
  grind

theorem inference (n l : Prop) : (usage «rabbi-yehoshua-b-levi» n l ∧ ¬l) ↔ n ∧ ¬l := by
  unfold usage at *
  grind

end Talmud.LeviteLabel
