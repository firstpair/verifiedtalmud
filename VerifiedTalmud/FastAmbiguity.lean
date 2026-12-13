import VerifiedTalmud.Catalog

namespace Talmud.FastAmbiguity
open Catalog
set_option autoImplicit false

def concern (p : Person) (i f c : Prop) := p=«rav» ∧ ((i → ¬f) ∧ (c ↔ f))

theorem formula (i f c : Prop) (x : concern «rav» i f c) (a : i) : ¬c ∧ ¬f := by
  unfold concern at *
  grind

theorem silence (i : Prop) : (concern «rav» i False False ∧ concern «rav» i True True) ↔ ¬i := by
  unfold concern at *
  grind

end Talmud.FastAmbiguity
