import VerifiedTalmud.Catalog

namespace Talmud.PreparationPressure
open Catalog
set_option autoImplicit false

def distinction (p : Person) (o t : Prop) := p=«rav-zera» ∧ (o ∨ ¬t)

theorem fail (o t : Prop) : ¬distinction «rav-zera» o t ↔ ¬o ∧ t := by
  unfold distinction at *
  grind

theorem isolate (o t : Prop) (h : distinction «rav-zera» o t) : ¬(o ∧ ¬t) ↔ (o ↔ t) := by
  unfold distinction at *
  grind

end Talmud.PreparationPressure
