import VerifiedTalmud.Catalog

namespace Talmud.FuelContrast
open Catalog
set_option autoImplicit false

def scope (p : Person) (f r b : Prop) := p=«rabbi-elazar-b-pedat» ∧ ((f → ¬b) ∧ (r → ¬f))

theorem redeemable (f r b : Prop) (x : scope «rabbi-elazar-b-pedat» f r b) (y : r) : ¬f ∧ scope «rabbi-elazar-b-pedat» False r (¬b) := by
  unfold scope at *
  grind

theorem purchase (r b : Prop) : (scope «rabbi-elazar-b-pedat» True r b ↔ ¬r ∧ ¬b) ∧ (b → ¬scope «rabbi-elazar-b-pedat» True r b) := by
  unfold scope at *
  grind

end Talmud.FuelContrast
