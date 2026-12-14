import VerifiedTalmud.Catalog

namespace Talmud.ParallelAttribution
open Catalog
set_option autoImplicit false

def explanation (p : Person) (a b : Prop) := p=«rabbi-yochanan-b-napacha» ∧ (a ∨ b) ∨ p=«rabbi-shimon-b-lakish» ∧ (¬a ∨ ¬b)

theorem independent (a : Prop) : explanation «rabbi-yochanan-b-napacha» a True ∧ explanation «rabbi-shimon-b-lakish» a False := by
  have distinct : «rabbi-yochanan-b-napacha» ≠ «rabbi-shimon-b-lakish» := by decide
  unfold explanation at *
  grind

theorem joint (a b : Prop) : (explanation «rabbi-yochanan-b-napacha» a b ∧ explanation «rabbi-shimon-b-lakish» a b) ↔ (a ↔ ¬b) := by
  have distinct : «rabbi-yochanan-b-napacha» ≠ «rabbi-shimon-b-lakish» := by decide
  unfold explanation at *
  grind

end Talmud.ParallelAttribution
