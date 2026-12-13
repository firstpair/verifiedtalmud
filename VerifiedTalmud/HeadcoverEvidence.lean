import VerifiedTalmud.Catalog

namespace Talmud.HeadcoverEvidence
open Catalog
set_option autoImplicit false

def objection (p : Person) (m b d : Prop) := p=«rabbi-yochanan-b-napacha» ∧ ((m ∨ b) ∧ (m → ¬d) ∧ (b → ¬d))

theorem dismiss (m b d : Prop) (h : objection «rabbi-yochanan-b-napacha» m b d) : ¬d ∧ (¬m → b) := by
  unfold objection at *
  grind

theorem independent (m : Prop) : objection «rabbi-yochanan-b-napacha» m True False ∧ (objection «rabbi-yochanan-b-napacha» m False False ↔ m) := by
  unfold objection at *
  grind

end Talmud.HeadcoverEvidence
