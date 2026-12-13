import VerifiedTalmud.Catalog

namespace Talmud.CourtyardScope
open Catalog
set_option autoImplicit false

def channels (p : Person) (c f : Prop) := p=«rabbi-yochanan-b-napacha» ∧ c ∧ f ∨ p=«rabbi-shimon-b-lakish» ∧ ¬c ∧ ¬f

theorem paired (c f : Prop) (x : channels «rabbi-yochanan-b-napacha» c f ∨ channels «rabbi-shimon-b-lakish» c f) : (c ↔ f) ∧ (f ↔ channels «rabbi-yochanan-b-napacha» c f) := by
  have distinct : «rabbi-yochanan-b-napacha» ≠ «rabbi-shimon-b-lakish» := by decide
  unfold channels at *
  grind

theorem excluded (c f : Prop) : ¬channels «rabbi-yochanan-b-napacha» c f ∧ ¬channels «rabbi-shimon-b-lakish» c f ↔ ¬(c ↔ f) := by
  have distinct : «rabbi-yochanan-b-napacha» ≠ «rabbi-shimon-b-lakish» := by decide
  unfold channels at *
  grind

end Talmud.CourtyardScope
