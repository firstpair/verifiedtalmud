import VerifiedTalmud.Catalog

namespace Talmud.TrainingVows
open Catalog
set_option autoImplicit false

def scope (p : Person) (f s n : Prop) := f ∧ s ∧ (p=«rabbi-shimon-b-lakish» ∨ p=«rabbi-yochanan-b-napacha» ∧ n)

theorem separate (f s n : Prop) : scope «rabbi-shimon-b-lakish» f s n ∧ ¬scope «rabbi-yochanan-b-napacha» f s n ↔ f ∧ s ∧ ¬n := by
  have distinct : «rabbi-shimon-b-lakish» ≠ «rabbi-yochanan-b-napacha» := by decide
  unfold scope at *
  grind

theorem common (f s : Prop) : (scope «rabbi-shimon-b-lakish» f s True ↔ scope «rabbi-yochanan-b-napacha» f s True) ∧ (scope «rabbi-shimon-b-lakish» f s False ↔ scope «rabbi-yochanan-b-napacha» f s True) := by
  have distinct : «rabbi-shimon-b-lakish» ≠ «rabbi-yochanan-b-napacha» := by decide
  unfold scope at *
  grind

end Talmud.TrainingVows
