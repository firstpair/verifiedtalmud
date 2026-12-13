import VerifiedTalmud.Catalog

namespace Talmud.TrellisPenalty
open Catalog
set_option autoImplicit false

def trellis (p : Person) (b k : Prop) := b ∧ (p=«rabbi-yochanan-b-napacha» ∧ k ∨ p=«rabbi-shimon-b-lakish» ∧ ¬k)

theorem effect (b k : Prop) (x : trellis «rabbi-yochanan-b-napacha» b k ∨ trellis «rabbi-shimon-b-lakish» b k) : (k ↔ trellis «rabbi-yochanan-b-napacha» b k) ∧ (¬k ↔ trellis «rabbi-shimon-b-lakish» b k) := by
  have distinct : «rabbi-yochanan-b-napacha» ≠ «rabbi-shimon-b-lakish» := by decide
  unfold trellis at *
  grind

theorem history (b k : Prop) : (trellis «rabbi-yochanan-b-napacha» b k ∧ trellis «rabbi-shimon-b-lakish» b (¬k)) ↔ b ∧ k := by
  have distinct : «rabbi-yochanan-b-napacha» ≠ «rabbi-shimon-b-lakish» := by decide
  unfold trellis at *
  grind

end Talmud.TrellisPenalty
