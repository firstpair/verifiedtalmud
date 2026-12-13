import VerifiedTalmud.Catalog

namespace Talmud.OpeningDoubt
open Catalog
set_option autoImplicit false

def certain (p : Person) (l b z : Prop) := p=«rabbi-yehoshua-b-hananyah» ∧ (b ∧ (¬l → z))

theorem disjunction (l b z : Prop) (x : certain «rabbi-yehoshua-b-hananyah» l b z) : l ∨ z := by
  unfold certain at *
  grind

theorem alternative (l z : Prop) : (certain «rabbi-yehoshua-b-hananyah» l True z ∧ certain «rabbi-yehoshua-b-hananyah» (¬l) True z) ↔ z := by
  unfold certain at *
  grind

end Talmud.OpeningDoubt
