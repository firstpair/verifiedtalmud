import VerifiedTalmud.Catalog

namespace Talmud.CanopyFitness
open Catalog
set_option autoImplicit false

def acquire (p : Person) (c r f : Prop) := p=«rav-ashi» ∧ (c ∧ (¬r ∨ f))

theorem split (c f : Prop) : (acquire «rav-ashi» c False f ∧ ¬ acquire «rav-ashi» c True f) ↔ c ∧ ¬f := by
  unfold acquire at *
  grind

theorem agreement (c f : Prop) : (acquire «rav-ashi» c False f ↔ acquire «rav-ashi» c True f) ↔ (c → f) := by
  unfold acquire at *
  grind

end Talmud.CanopyFitness
