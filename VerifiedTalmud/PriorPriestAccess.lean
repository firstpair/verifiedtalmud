import VerifiedTalmud.Catalog

namespace Talmud.PriorPriestAccess
open Catalog
set_option autoImplicit false

def misuse (p : Person) (a b : Prop) := p=«rabbi-yehoshua-b-hananyah» ∧ ¬(a ∨ b)

theorem extend (a b : Prop) (h : misuse «rabbi-yehoshua-b-hananyah» a False) : misuse «rabbi-yehoshua-b-hananyah» a b ↔ ¬b := by
  unfold misuse at *
  grind

theorem merge (a b : Prop) : ¬misuse «rabbi-yehoshua-b-hananyah» a b ↔ ¬misuse «rabbi-yehoshua-b-hananyah» a False ∨ ¬misuse «rabbi-yehoshua-b-hananyah» False b := by
  unfold misuse at *
  grind

end Talmud.PriorPriestAccess
