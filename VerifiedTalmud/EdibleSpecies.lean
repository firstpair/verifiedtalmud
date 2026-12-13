import VerifiedTalmud.Catalog

namespace Talmud.EdibleSpecies
open Catalog
set_option autoImplicit false

def included (p : Person) (s t : Prop) := s ∧ (p=«rabbi-meir» ∨ p=«shimon-bar-yochai» ∧ ¬t)

theorem difference (s t : Prop) : (included «rabbi-meir» s t ∧ ¬included «shimon-bar-yochai» s t) ↔ s ∧ t := by
  have distinct : «rabbi-meir» ≠ «shimon-bar-yochai» := by decide
  unfold included at *
  grind

theorem joint (s t : Prop) : (¬included «rabbi-meir» s t ∧ ¬included «shimon-bar-yochai» s t) ↔ ¬s := by
  have distinct : «rabbi-meir» ≠ «shimon-bar-yochai» := by decide
  unfold included at *
  grind

end Talmud.EdibleSpecies
