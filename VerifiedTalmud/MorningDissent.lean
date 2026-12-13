import VerifiedTalmud.Catalog

namespace Talmud.MorningDissent
open Catalog
set_option autoImplicit false

def morning (p : Person) (f i : Prop) := p=«rabbi-yehoshua-b-hananyah» ∧ (¬i ∧ f)

theorem insufficient (f : Prop) : ¬morning «rabbi-yehoshua-b-hananyah» f True ∧ ¬morning «rabbi-yehoshua-b-hananyah» (¬f) True := by
  unfold morning at *
  grind

theorem informative (f i : Prop) (h : morning «rabbi-yehoshua-b-hananyah» f i) : f ∧ ¬i ∧ ¬morning «rabbi-yehoshua-b-hananyah» (¬f) i := by
  unfold morning at *
  grind

end Talmud.MorningDissent
