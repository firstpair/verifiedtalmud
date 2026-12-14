import VerifiedTalmud.Catalog

namespace Talmud.TwoReadingsOnePrediction
open Catalog
set_option autoImplicit false

def reading (p : Person) (m r f : Prop) := p=«rabbi-yehoshua-b-hananyah» ∧ ((m ↔ r) ∧ f)

theorem invariant (m r f a b : Prop) (x : reading «rabbi-yehoshua-b-hananyah» m r f) (y : reading «rabbi-yehoshua-b-hananyah» (¬m) a b) : (f ↔ b) ∧ (r ↔ ¬a) := by
  unfold reading at *
  grind

theorem partialAnswer (m r f : Prop) (x : reading «rabbi-yehoshua-b-hananyah» m r f) : (f ∧ ¬r ↔ ¬m) := by
  unfold reading at *
  grind

end Talmud.TwoReadingsOnePrediction
