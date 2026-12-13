import VerifiedTalmud.Catalog

namespace Talmud.PastOathScope
open Catalog
set_option autoImplicit false

def included (p : Person) (t c f : Prop) := p=«rava» ∧ (t ∧ ¬(c ↔ f))

theorem alternatives (t c f : Prop) (h : included «rava» t c f) : included «rava» t (¬c) (¬f) ∧ ¬included «rava» t (¬c) f := by
  unfold included at *
  grind

theorem scope (t f : Prop) : (included «rava» t True f ∨ included «rava» t False f) ↔ t := by
  unfold included at *
  grind

end Talmud.PastOathScope
