import VerifiedTalmud.Catalog

namespace Talmud.ReedAlternative
open Catalog
set_option autoImplicit false

def alternative (p : Person) (c d r a : Prop) := p=«rav-ashi» ∧ (c ∧ (a ↔ d ∨ r))

theorem substitute (c d r : Prop) (x : c) : (alternative «rav-ashi» c d False True ↔ d) ∧ (alternative «rav-ashi» c False r True ↔ r) := by
  unfold alternative at *
  grind

theorem removeOne (c d r a : Prop) (h : alternative «rav-ashi» c d r a) : (¬alternative «rav-ashi» c False r a ↔ d ∧ ¬r) := by
  unfold alternative at *
  grind

end Talmud.ReedAlternative
