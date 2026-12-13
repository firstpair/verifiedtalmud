import VerifiedTalmud.Catalog

namespace Talmud.SmallPortions
open Catalog
set_option autoImplicit false

def washing (p : Person) (d t : Prop) := p=«rabbi-yehoshua-b-levi» ∧ (¬(d ∧ t))

theorem methods (d t : Prop) (x : washing «rabbi-yehoshua-b-levi» d t) (y : d ∨ t) : (d ↔ ¬t) ∧ (¬d ↔ t) := by
  unfold washing at *
  grind

theorem middle (d t : Prop) (x : washing «rabbi-yehoshua-b-levi» d t) : (¬(d ↔ ¬t) ↔ ¬d ∧ ¬t) ∧ washing «rabbi-yehoshua-b-levi» False False := by
  unfold washing at *
  grind

end Talmud.SmallPortions
