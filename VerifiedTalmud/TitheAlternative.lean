import VerifiedTalmud.Catalog

namespace Talmud.TitheAlternative
open Catalog
set_option autoImplicit false

def liability (p : Person) (b f : Prop) := p=«rav-pappa» ∧ (b ∨ f)

theorem rationale (f : Prop) : (liability «rav-pappa» True f ∧ ¬ liability «rav-pappa» False f) ↔ ¬f := by
  unfold liability at *
  grind

theorem insufficient (f : Prop) : (liability «rav-pappa» True f ↔ liability «rav-pappa» True (¬f)) ∧ ¬(liability «rav-pappa» False f ↔ liability «rav-pappa» False (¬f)) := by
  unfold liability at *
  grind

end Talmud.TitheAlternative
