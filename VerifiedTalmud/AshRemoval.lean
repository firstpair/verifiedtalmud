import VerifiedTalmud.Catalog

namespace Talmud.AshRemoval
open Catalog
set_option autoImplicit false

def criterion (p : Person) (a g : Prop) := p=«rabbi-yochanan-b-napacha» ∧ a ∨ p=«rabbi-shimon-b-lakish» ∧ g

theorem removal (a g : Prop) : (criterion «rabbi-yochanan-b-napacha» a g ∧ ¬criterion «rabbi-shimon-b-lakish» a g) ↔ a ∧ ¬g := by
  have distinct : «rabbi-yochanan-b-napacha» ≠ «rabbi-shimon-b-lakish» := by decide
  unfold criterion at *
  grind

theorem reverse (a g : Prop) (x : g → a) : (criterion «rabbi-shimon-b-lakish» a g → criterion «rabbi-yochanan-b-napacha» a g) ∧ ((criterion «rabbi-yochanan-b-napacha» a g ↔ criterion «rabbi-shimon-b-lakish» a g) ↔ (a ↔ g)) := by
  have distinct : «rabbi-yochanan-b-napacha» ≠ «rabbi-shimon-b-lakish» := by decide
  unfold criterion at *
  grind

end Talmud.AshRemoval
