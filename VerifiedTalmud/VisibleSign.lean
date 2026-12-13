import VerifiedTalmud.Catalog

namespace Talmud.VisibleSign
open Catalog
set_option autoImplicit false

def contrast (p : Person) (n s : Prop) := p=«rabbi-eliezer-b-hyrcanus» ∧ (n ∧ ¬s)

theorem demonstration (n s : Prop) (h : contrast «rabbi-eliezer-b-hyrcanus» n s) : ¬(n ↔ s) ∧ ¬(n → s) := by
  unfold contrast at *
  grind

theorem missing (n s : Prop) (k : ¬s) : ¬contrast «rabbi-eliezer-b-hyrcanus» n s ↔ ¬n := by
  unfold contrast at *
  grind

end Talmud.VisibleSign
