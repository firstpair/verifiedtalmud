import VerifiedTalmud.Catalog

namespace Talmud.ProcessionChoice
open Catalog
set_option autoImplicit false

def shortRoad (p : Person) (c s t : Prop) := p=«rav-zera» ∧ (¬c ∧ (¬s ∨ t))

theorem extension (c t : Prop) : (shortRoad «rav-zera» c True t ↔ shortRoad «rav-zera» c False t) ↔ c ∨ t := by
  unfold shortRoad at *
  grind

theorem distinguishing (c t : Prop) : (shortRoad «rav-zera» c False t ∧ ¬shortRoad «rav-zera» c True t) ↔ ¬c ∧ ¬t := by
  unfold shortRoad at *
  grind

end Talmud.ProcessionChoice
