import VerifiedTalmud.Catalog

namespace Talmud.ConcurrentDamages
open Catalog
set_option autoImplicit false

def payment (p : Person) (c l : Prop) := ¬c ∧ (p=«rabbi-yochanan-b-napacha» ∨ p=«rabbi-shimon-b-lakish» ∧ ¬l)

theorem divide (c l : Prop) : (payment «rabbi-yochanan-b-napacha» c l ∧ ¬payment «rabbi-shimon-b-lakish» c l) ↔ l ∧ ¬c := by
  have distinct : «rabbi-yochanan-b-napacha» ≠ «rabbi-shimon-b-lakish» := by decide
  unfold payment at *
  grind

theorem uniform (c l : Prop) (h : payment «rabbi-shimon-b-lakish» c l) : payment «rabbi-yochanan-b-napacha» c l ∧ ¬payment «rabbi-yochanan-b-napacha» (¬c) l := by
  have distinct : «rabbi-yochanan-b-napacha» ≠ «rabbi-shimon-b-lakish» := by decide
  unfold payment at *
  grind

end Talmud.ConcurrentDamages
