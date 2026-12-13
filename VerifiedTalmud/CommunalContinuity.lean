import VerifiedTalmud.Catalog

namespace Talmud.CommunalContinuity
open Catalog
set_option autoImplicit false

def continuity (p : Person) (i s c : Prop) := p=«rav-pappa» ∧ ((s → i) ∧ (s → c))

theorem overreach (i s : Prop) (x : continuity «rav-pappa» i s True) (h : ¬i) : ¬s ∧ ¬continuity «rav-pappa» i True True := by
  unfold continuity at *
  grind

theorem separation (s : Prop) : (continuity «rav-pappa» False s True ∧ continuity «rav-pappa» False s False) ↔ ¬s := by
  unfold continuity at *
  grind

end Talmud.CommunalContinuity
