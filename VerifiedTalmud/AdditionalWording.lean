import VerifiedTalmud.Catalog

namespace Talmud.AdditionalWording
open Catalog
set_option autoImplicit false

def reading (p : Person) (f a d : Prop) := p=«rabbi-elazar-b-azaryah» ∧ ((f ∨ d) ∧ (d → a))

theorem wording (f a d : Prop) (x : reading «rabbi-elazar-b-azaryah» f a d) (y : ¬a) : f ∧ ¬d := by
  unfold reading at *
  grind

theorem alternative (f a d : Prop) (x : reading «rabbi-elazar-b-azaryah» f a d) (y : ¬f) : a ∧ d := by
  unfold reading at *
  grind

end Talmud.AdditionalWording
