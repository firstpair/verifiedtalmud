import VerifiedTalmud.Catalog

namespace Talmud.FallConcern
open Catalog
set_option autoImplicit false

def concern (p : Person) (s f : Prop) := p=«rav-huna» ∧ (f ∧ ¬s)

theorem contrast (s f : Prop) : (concern «rav-huna» s f ∧ ¬concern «rav-huna» True f) ↔ f ∧ ¬s := by
  unfold concern at *
  grind

theorem exclusive (s f : Prop) (x : concern «rav-huna» s f) : (s ↔ ¬f) ∧ ¬concern «rav-huna» f s := by
  unfold concern at *
  grind

end Talmud.FallConcern
