import VerifiedTalmud.Catalog

namespace Talmud.StudyInterruption
open Catalog
set_option autoImplicit false

def interrupt (p : Person) (s t : Prop) := p=«shimon-bar-yochai» ∧ ¬s ∧ ¬t ∨ p=«rabbi-yochanan-b-napacha» ∧ s ∧ t

theorem middle (s t : Prop) (x : s) (y : ¬t) : ¬interrupt «shimon-bar-yochai» s t ∧ ¬interrupt «rabbi-yochanan-b-napacha» s t := by
  have distinct : «shimon-bar-yochai» ≠ «rabbi-yochanan-b-napacha» := by decide
  unfold interrupt at *
  grind

theorem reconstruct (s t : Prop) (h : interrupt «shimon-bar-yochai» s t ∨ interrupt «rabbi-yochanan-b-napacha» s t) : (s ↔ t) ∧ (interrupt «shimon-bar-yochai» s t ↔ ¬t) := by
  have distinct : «shimon-bar-yochai» ≠ «rabbi-yochanan-b-napacha» := by decide
  unfold interrupt at *
  grind

end Talmud.StudyInterruption
