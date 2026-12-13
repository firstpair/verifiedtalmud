import VerifiedTalmud.Catalog

namespace Talmud.HabitableRuin
open Catalog
set_option autoImplicit false

def supports (p : Person) (c h r : Prop) := c ∧ (h ∨ p=«rabbi-yochanan-b-napacha» ∧ r)

theorem gap (c h r : Prop) : (supports «rabbi-yochanan-b-napacha» c h r ∧ ¬supports «shmuel-(amora)» c h r) ↔ c ∧ ¬h ∧ r := by
  have y : «shmuel-(amora)» ≠ «rabbi-yochanan-b-napacha» := by decide
  unfold supports
  grind

theorem path (c h : Prop) : (supports «rabbi-yochanan-b-napacha» c h True ∧ ¬supports «rabbi-yochanan-b-napacha» c h False) ↔ c ∧ ¬h := by
  unfold supports at *
  grind

end Talmud.HabitableRuin
