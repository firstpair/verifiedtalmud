import VerifiedTalmud.Catalog

namespace Talmud.SmallAdvance
open Catalog
set_option autoImplicit false

def concern (p : Person) (c r : Prop) := p=«rav-ashi» ∧ (c ∧ ¬r)

theorem determinative (c r : Prop) (x : c) : ¬concern «rav-ashi» c r ↔ r := by
  unfold concern at *
  grind

theorem change (c r s : Prop) (h : concern «rav-ashi» c r) (k : ¬concern «rav-ashi» c s) : ¬r ∧ s ∧ ¬(r ↔ s) := by
  unfold concern at *
  grind

end Talmud.SmallAdvance
