import VerifiedTalmud.Catalog

namespace Talmud.StudyRecall
open Catalog
set_option autoImplicit false

def retention (p : Person) (s b f : Prop) := p=«rabbi-yochanan-b-napacha» ∧ ((s → ¬f) ∧ (b → ¬f))

theorem loss (s b f : Prop) (h : retention «rabbi-yochanan-b-napacha» s b f) (x : f) : ¬s ∧ ¬b := by
  unfold retention at *
  grind

theorem converse (s b : Prop) : (retention «rabbi-yochanan-b-napacha» s b True ∧ retention «rabbi-yochanan-b-napacha» s b False) ↔ ¬s ∧ ¬b := by
  unfold retention at *
  grind

end Talmud.StudyRecall
