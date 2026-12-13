import VerifiedTalmud.Catalog

namespace Talmud.PriestlyHosea
open Catalog
set_option autoImplicit false

def bar (p : Person) (c f z : Prop) := p=«rav-huna» ∧ (c ∧ (¬f ∨ z))

theorem distinction (f z : Prop) : (bar «rav-huna» True f z ∧ ¬ bar «rav-huna» False f z) ↔ ¬f ∨ z := by
  unfold bar at *
  grind

theorem added (c z : Prop) : (bar «rav-huna» c False z ∧ ¬bar «rav-huna» c True z) ↔ c ∧ ¬z := by
  unfold bar at *
  grind

end Talmud.PriestlyHosea
