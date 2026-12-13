import VerifiedTalmud.Catalog

namespace Talmud.DayAllotment
open Catalog
set_option autoImplicit false

def division (p : Person) (l d : Prop) := (p=«rabbi-yochanan-b-napacha» ∨ p=«rabbi-shimon-b-lakish») ∧ ¬(l ∧ d)

theorem exclusive (l d : Prop) (h : division «rabbi-yochanan-b-napacha» l d) (x : l ∨ d) : (l ↔ ¬d) ∧ (d ↔ ¬l) := by
  have distinct : «rabbi-yochanan-b-napacha» ≠ «rabbi-shimon-b-lakish» := by decide
  unfold division at *
  grind

theorem vacancy (l d : Prop) (h : division «rabbi-shimon-b-lakish» l d) : (¬(l ↔ ¬d) ↔ ¬l ∧ ¬d) ∧ division «rabbi-shimon-b-lakish» False False := by
  have distinct : «rabbi-yochanan-b-napacha» ≠ «rabbi-shimon-b-lakish» := by decide
  unfold division at *
  grind

end Talmud.DayAllotment
