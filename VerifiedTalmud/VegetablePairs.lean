import VerifiedTalmud.Catalog

namespace Talmud.VegetablePairs
open Catalog
set_option autoImplicit false

def bed (p : Person) (v s k : Prop) := p=«rav» ∧ ((v ∨ k → s))

theorem compatibility (v s : Prop) : (bed «rav» v s True ∧ bed «rav» v s False) ↔ s := by
  unfold bed at *
  grind

theorem countermodel (v k : Prop) : (bed «rav» v True k ∧ ¬bed «rav» v False k) ↔ v ∨ k := by
  unfold bed at *
  grind

end Talmud.VegetablePairs
