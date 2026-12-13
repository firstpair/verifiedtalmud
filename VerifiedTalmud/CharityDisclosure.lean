import VerifiedTalmud.Catalog

namespace Talmud.CharityDisclosure
open Catalog
set_option autoImplicit false

def procedure (p : Person) (c d : Prop) := p=«rav-pappa» ∧ c ∧ d

theorem condition (c d : Prop) (x : c) : ¬procedure «rav-pappa» c d ↔ ¬d := by
  unfold procedure at *
  grind

theorem alternative (c d : Prop) (x : ¬procedure «rav-pappa» c d) : procedure «rav-pappa» c True ↔ c ∧ ¬d := by
  unfold procedure at *
  grind

end Talmud.CharityDisclosure
