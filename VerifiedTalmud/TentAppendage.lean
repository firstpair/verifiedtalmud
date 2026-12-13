import VerifiedTalmud.Catalog

namespace Talmud.TentAppendage
open Catalog
set_option autoImplicit false

def qualification (p : Person) (c n t : Prop) := p=«rabbi-yochanan-b-napacha» ∧ (c ∧ (¬t → ¬n))

theorem counted (c n t : Prop) (h : qualification «rabbi-yochanan-b-napacha» c n t) (x : n) : t ∧ c ∧ ¬qualification «rabbi-yochanan-b-napacha» c n False := by
  unfold qualification at *
  grind

theorem uncounted (c n : Prop) : (qualification «rabbi-yochanan-b-napacha» c n True ∧ qualification «rabbi-yochanan-b-napacha» c n False) ↔ c ∧ ¬n := by
  unfold qualification at *
  grind

end Talmud.TentAppendage
