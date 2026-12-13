import VerifiedTalmud.Catalog

namespace Talmud.MaterialDifferences
open Catalog
set_option autoImplicit false

def conflict (p : Person) (d i r : Prop) := p=«rav-chisda» ∧ (d ∧ (i ∨ r))

theorem clothing (d i r : Prop) (x : d) (y : ¬i) : conflict «rav-chisda» d i r ↔ r := by
  unfold conflict at *
  grind

theorem change (d i : Prop) : (conflict «rav-chisda» d i True ∧ ¬conflict «rav-chisda» d i False) ↔ d ∧ ¬i := by
  unfold conflict at *
  grind

end Talmud.MaterialDifferences
