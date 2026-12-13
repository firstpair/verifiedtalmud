import VerifiedTalmud.Catalog

namespace Talmud.AutomaticProduce
open Catalog
set_option autoImplicit false

def reading (p : Person) (u a : Prop) := (p=«rabbi-shimon-b-lakish» ∧ u ∧ a) ∨ (p=«rabbi-yochanan-b-napacha» ∧ ¬u)

theorem exclude (u a : Prop) : ¬ (reading «rabbi-shimon-b-lakish» u a ∧ reading «rabbi-yochanan-b-napacha» u a) := by
  have distinct : «rabbi-shimon-b-lakish» ≠ «rabbi-yochanan-b-napacha» := by decide
  unfold reading at *
  grind

theorem gap (u a : Prop) : (¬ reading «rabbi-shimon-b-lakish» u a ∧ ¬ reading «rabbi-yochanan-b-napacha» u a) ↔ u ∧ ¬a := by
  have distinct : «rabbi-shimon-b-lakish» ≠ «rabbi-yochanan-b-napacha» := by decide
  unfold reading at *
  grind

end Talmud.AutomaticProduce
