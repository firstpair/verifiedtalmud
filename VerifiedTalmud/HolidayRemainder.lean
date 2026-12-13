import VerifiedTalmud.Catalog

namespace Talmud.HolidayRemainder
open Catalog
set_option autoImplicit false

def allocation (p : Person) (m a d : Prop) := (p=«rabbi-yochanan-b-napacha» ∧ m ∧ ¬a ∧ d) ∨ (p=«rabbi-shimon-b-lakish» ∧ ¬m ∧ a ∧ ¬d)

theorem assignment (m a d : Prop) (x : allocation «rabbi-yochanan-b-napacha» m a d ∨ allocation «rabbi-shimon-b-lakish» m a d) : (d ↔ m) ∧ (d ↔ ¬a) := by
  have distinct : «rabbi-yochanan-b-napacha» ≠ «rabbi-shimon-b-lakish» := by decide
  unfold allocation at *
  grind

theorem reverse (m a d : Prop) (x : allocation «rabbi-yochanan-b-napacha» m a d) : allocation «rabbi-shimon-b-lakish» (¬m) (¬a) (¬d) ∧ ¬allocation «rabbi-shimon-b-lakish» (¬m) (¬a) d := by
  have distinct : «rabbi-yochanan-b-napacha» ≠ «rabbi-shimon-b-lakish» := by decide
  unfold allocation at *
  grind

end Talmud.HolidayRemainder
