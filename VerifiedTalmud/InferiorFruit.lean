import VerifiedTalmud.Catalog

namespace Talmud.InferiorFruit
open Catalog
set_option autoImplicit false

def effect (p : Person) (b a : Prop) := p=«rabbi-shimon-b-lakish» ∧ b ∧ a ∨ p=«rabbi-yochanan-b-napacha» ∧ b ∧ ¬a

theorem dispute (b a : Prop) : ¬(effect «rabbi-shimon-b-lakish» b a ↔ effect «rabbi-yochanan-b-napacha» b a) ↔ b := by
  have distinct : «rabbi-shimon-b-lakish» ≠ «rabbi-yochanan-b-napacha» := by decide
  unfold effect at *
  grind

theorem infer (p : Person) (b a : Prop) (h : effect p b a) : (a ↔ p=«rabbi-shimon-b-lakish») ∧ (¬a ↔ p=«rabbi-yochanan-b-napacha») := by
  have distinct : «rabbi-shimon-b-lakish» ≠ «rabbi-yochanan-b-napacha» := by decide
  unfold effect at *
  grind

end Talmud.InferiorFruit
