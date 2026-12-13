import VerifiedTalmud.Catalog

namespace Talmud.VocalControl
open Catalog
set_option autoImplicit false

def voice (p : Person) (c f l : Prop) := p=«rabbi-yose-b-chanina» ∧ ((l ↔ c ∧ f))

theorem movement (c f g l r : Prop) (x : voice «rabbi-yose-b-chanina» c f l) (y : voice «rabbi-yose-b-chanina» c g r) : (¬(l ↔ r) ↔ c ∧ ¬(f ↔ g)) := by
  unfold voice at *
  grind

theorem counter (c f : Prop) : (voice «rabbi-yose-b-chanina» c f True ∧ voice «rabbi-yose-b-chanina» c (¬f) False) ↔ c ∧ f := by
  unfold voice at *
  grind

end Talmud.VocalControl
