import VerifiedTalmud.Catalog

namespace Talmud.SurplusConditions
open Catalog
set_option autoImplicit false

def caseSplit (p : Person) (s m : Prop) := p=«rav-pappa» ∧ (¬(s ∧ m) ∧ ¬(¬s ∧ ¬m))

theorem limits (s m : Prop) (h : caseSplit «rav-pappa» s m) : (s ↔ ¬m) ∧ (m ↔ ¬s) := by
  unfold caseSplit at *
  grind

theorem selection (s : Prop) : (caseSplit «rav-pappa» s False ↔ s) ∧ caseSplit «rav-pappa» False True := by
  unfold caseSplit at *
  grind

end Talmud.SurplusConditions
