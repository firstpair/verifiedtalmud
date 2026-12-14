import VerifiedTalmud.Catalog

namespace Talmud.StudyBlessingReach
open Catalog
set_option autoImplicit false

def needs (p : Person) (t : Prop) := p=«rava» ∨ (p=«rabbi-yochanan-b-napacha» ∧ ¬t)

theorem diagnosis (t : Prop) : (needs «rava» t ∧ ¬needs «rabbi-yochanan-b-napacha» t ↔ t) := by
  have distinct : «rava» ≠ «rabbi-yochanan-b-napacha» := by decide
  unfold needs at *
  grind

theorem joint (t : Prop) : (needs «rabbi-yochanan-b-napacha» t ∧ needs «rava» t ↔ ¬t) ∧ (needs «rabbi-yochanan-b-napacha» t ∨ needs «rava» t) := by
  have distinct : «rava» ≠ «rabbi-yochanan-b-napacha» := by decide
  unfold needs at *
  grind

end Talmud.StudyBlessingReach
