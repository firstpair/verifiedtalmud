import VerifiedTalmud.Catalog

namespace Talmud.ThirdDegree
open Catalog
set_option autoImplicit false

def graded (p : Person) (s t : Prop) := p=«rabbi-yehoshua-b-hananyah» ∧ s ∧ t

theorem inverse (s t : Prop) (a : graded «rabbi-yehoshua-b-hananyah» s t) : ¬(s → ¬t) ∧ (¬t → ¬s) := by
  unfold graded at *
  grind

theorem weaker (s t : Prop) (a : s) : ¬graded «rabbi-yehoshua-b-hananyah» s t ↔ ¬t := by
  unfold graded at *
  grind

end Talmud.ThirdDegree
