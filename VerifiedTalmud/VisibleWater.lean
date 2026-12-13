import VerifiedTalmud.Catalog

namespace Talmud.VisibleWater
open Catalog
set_option autoImplicit false

def contrast (p : Person) (v a : Prop) := p=«rabbi-meir» ∧ (a ∧ v)

theorem dispute (v : Prop) : (contrast «rabbi-meir» v True ∧ ¬contrast «rabbi-meir» v False) ↔ v := by
  unfold contrast at *
  grind

theorem evidence (v a : Prop) (h : contrast «rabbi-meir» v a) : ¬contrast «rabbi-meir» (¬v) a ∧ ¬contrast «rabbi-meir» v (¬a) := by
  unfold contrast at *
  grind

end Talmud.VisibleWater
