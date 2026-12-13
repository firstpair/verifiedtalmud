import VerifiedTalmud.Catalog

namespace Talmud.FloodReading
open Catalog
set_option autoImplicit false

def flood (p : Person) (q c : Prop) := (p=«rabbi-yochanan-b-napacha» ∧ q ∧ c) ∨ (p=«rabbi-shimon-b-lakish» ∧ ¬q ∧ ¬c)

theorem rival (q c : Prop) : flood «rabbi-yochanan-b-napacha» q c ↔ flood «rabbi-shimon-b-lakish» (¬q) (¬c) := by
  have distinct : «rabbi-yochanan-b-napacha» ≠ «rabbi-shimon-b-lakish» := by decide
  unfold flood at *
  grind

theorem omitted (q c : Prop) : ¬flood «rabbi-yochanan-b-napacha» q c ∧ ¬flood «rabbi-shimon-b-lakish» q c ↔ ¬(q ↔ c) := by
  have distinct : «rabbi-yochanan-b-napacha» ≠ «rabbi-shimon-b-lakish» := by decide
  unfold flood at *
  grind

end Talmud.FloodReading
