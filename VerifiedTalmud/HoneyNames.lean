import VerifiedTalmud.Catalog

namespace Talmud.HoneyNames
open Catalog
set_option autoImplicit false

def honey (p : Person) (f a z : Prop) := p=«rabbi-yochanan-b-napacha» ∧ (z ↔ f) ∨ p=«rabbi-shimon-b-lakish» ∧ (z ↔ a)

theorem difference (f a : Prop) : (honey «rabbi-yochanan-b-napacha» f a True ∧ honey «rabbi-shimon-b-lakish» f a False) ↔ f ∧ ¬a := by
  have distinct : «rabbi-yochanan-b-napacha» ≠ «rabbi-shimon-b-lakish» := by decide
  unfold honey at *
  grind

theorem ambiguity (f a : Prop) : ((honey «rabbi-yochanan-b-napacha» f a True ∧ honey «rabbi-shimon-b-lakish» f a True) ∨ (honey «rabbi-yochanan-b-napacha» f a False ∧ honey «rabbi-shimon-b-lakish» f a False)) ↔ (f ↔ a) := by
  have distinct : «rabbi-yochanan-b-napacha» ≠ «rabbi-shimon-b-lakish» := by decide
  unfold honey at *
  grind

end Talmud.HoneyNames
