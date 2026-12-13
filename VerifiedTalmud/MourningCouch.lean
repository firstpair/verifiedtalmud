import VerifiedTalmud.Catalog

namespace Talmud.MourningCouch
open Catalog
set_option autoImplicit false

def couch (p : Person) (d t s : Prop) := p=«rabbi-yehudah-b-ilai» ∧ ((d → ¬t ∧ ¬s) ∧ (s → t))

theorem objection (d t s : Prop) (x : couch «rabbi-yehudah-b-ilai» d t s) (h : t ∨ s) : ¬d ∧ t := by
  unfold couch at *
  grind

theorem application (d t : Prop) : (couch «rabbi-yehudah-b-ilai» d t True ∧ couch «rabbi-yehudah-b-ilai» d t False) ↔ ¬d ∧ t := by
  unfold couch at *
  grind

end Talmud.MourningCouch
