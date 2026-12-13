import VerifiedTalmud.Catalog

namespace Talmud.TouchReport
open Catalog
set_option autoImplicit false

def applies (p : Person) (t : Prop) := p=«rabbi-shimon-b-lakish» ∧ t ∨ p=«rabbi-yochanan-b-napacha» ∧ ¬t

theorem scope (t : Prop) : applies «rabbi-shimon-b-lakish» t ↔ ¬applies «rabbi-yochanan-b-napacha» t := by
  have distinct : «rabbi-shimon-b-lakish» ≠ «rabbi-yochanan-b-napacha» := by decide
  unfold applies at *
  grind

theorem infer (p : Person) (t : Prop) (h : applies p t) : (p=«rabbi-shimon-b-lakish» ↔ t) ∧ (p=«rabbi-yochanan-b-napacha» ↔ ¬t) := by
  have distinct : «rabbi-shimon-b-lakish» ≠ «rabbi-yochanan-b-napacha» := by decide
  unfold applies at *
  grind

end Talmud.TouchReport
