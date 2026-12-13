import VerifiedTalmud.Catalog

namespace Talmud.RemainingMoisture
open Catalog
set_option autoImplicit false

def blocked (p : Person) (t f : Prop) := p=«rav-ashi» ∧ t ∨ f

theorem gap (t f : Prop) : blocked «rav-ashi» t f ∧ ¬t ↔ f ∧ ¬t := by
  unfold blocked at *
  grind

theorem contrast (t f : Prop) : ¬blocked «rav-ashi» (¬t) (¬f) ↔ t ∧ f := by
  unfold blocked at *
  grind

end Talmud.RemainingMoisture
