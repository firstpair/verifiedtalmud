import VerifiedTalmud.Catalog

namespace Talmud.RevisedFaces
open Catalog
set_option autoImplicit false

def impure (p : Person) (f : Prop) := ¬f ∨ p=«rabbi-shimon-b-lakish»

theorem split (f : Prop) : (impure «rabbi-shimon-b-lakish» f ∧ ¬impure «rabbi-yochanan-b-napacha» f) ↔ f := by
  have distinct : «rabbi-shimon-b-lakish» ≠ «rabbi-yochanan-b-napacha» := by decide
  unfold impure at *
  grind

theorem unchanged (f : Prop) (h : impure «rabbi-yochanan-b-napacha» f) : ¬f ∧ impure «rabbi-shimon-b-lakish» f := by
  have distinct : «rabbi-shimon-b-lakish» ≠ «rabbi-yochanan-b-napacha» := by decide
  unfold impure at *
  grind

end Talmud.RevisedFaces
