import VerifiedTalmud.Catalog

namespace Talmud.ContactGrade
open Catalog
set_option autoImplicit false

def liability (p : Person) (m : Prop) := p=«rabbi-shimon-b-lakish» ∨ p=«rabbi-yochanan-b-napacha» ∧ m

theorem gap (m : Prop) : liability «rabbi-shimon-b-lakish» m ∧ ¬liability «rabbi-yochanan-b-napacha» m ↔ ¬m := by
  have distinct : «rabbi-shimon-b-lakish» ≠ «rabbi-yochanan-b-napacha» := by decide
  unfold liability at *
  grind

theorem joint (m : Prop) : liability «rabbi-shimon-b-lakish» m ∧ liability «rabbi-yochanan-b-napacha» m ↔ m := by
  have distinct : «rabbi-shimon-b-lakish» ≠ «rabbi-yochanan-b-napacha» := by decide
  unfold liability at *
  grind

end Talmud.ContactGrade
