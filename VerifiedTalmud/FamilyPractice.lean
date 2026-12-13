import VerifiedTalmud.Catalog

namespace Talmud.FamilyPractice
open Catalog
set_option autoImplicit false

def evidence (p : Person) (f t : Prop) := p=«rabbi-yehoshua-b-hananyah» ∧ f ∧ t

theorem counter (f t : Prop) (h : evidence «rabbi-yehoshua-b-hananyah» f t) : ¬(f → ¬t) ∧ ¬(t → ¬f) := by
  unfold evidence at *
  grind

theorem scope (f t : Prop) : ¬evidence «rabbi-yehoshua-b-hananyah» f t ↔ ¬f ∨ ¬t := by
  unfold evidence at *
  grind

end Talmud.FamilyPractice
