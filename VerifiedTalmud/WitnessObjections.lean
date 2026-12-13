import VerifiedTalmud.Catalog

namespace Talmud.WitnessObjections
open Catalog
set_option autoImplicit false

def objection (p : Person) (single woman relative : Prop) :=
  (p = «rabbi-yehoshua-b-hananyah» ∧ single) ∨ (p = «rabbi-akiva» ∧ (woman ∨ relative))

theorem separate (s w r : Prop) :
    objection «rabbi-yehoshua-b-hananyah» s w r ∧ ¬objection «rabbi-akiva» s w r ↔ s ∧ ¬w ∧ ¬r := by
  have h : «rabbi-yehoshua-b-hananyah» ≠ «rabbi-akiva» := by decide
  unfold objection
  grind

theorem both (s w r : Prop) :
    objection «rabbi-yehoshua-b-hananyah» s w r ∧ objection «rabbi-akiva» s w r ↔ s ∧ (w ∨ r) := by
  have h : «rabbi-yehoshua-b-hananyah» ≠ «rabbi-akiva» := by decide
  unfold objection
  grind

end Talmud.WitnessObjections
