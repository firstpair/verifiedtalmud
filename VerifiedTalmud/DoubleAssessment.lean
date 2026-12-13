import VerifiedTalmud.Catalog

namespace Talmud.DoubleAssessment
open Catalog
set_option autoImplicit false

def reading (p : Person) (s l d : Prop) := p=«rabbi-yochanan-b-napacha» ∧ ((d → s ∧ l))

theorem partialAct (s d : Prop) (x : reading «rabbi-yochanan-b-napacha» s False d) (h : s) : ¬d ∧ ¬(s → d) := by
  unfold reading at *
  grind

theorem converse (s l : Prop) : (reading «rabbi-yochanan-b-napacha» s l True ∧ reading «rabbi-yochanan-b-napacha» s l False) ↔ s ∧ l := by
  unfold reading at *
  grind

end Talmud.DoubleAssessment
