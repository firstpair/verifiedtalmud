import VerifiedTalmud.Catalog

namespace Talmud.MiggoBarrier
open Catalog
set_option autoImplicit false

def support (p : Person) (m c g : Prop) := p=«rav-nachman-b-yaakov» ∧ ((g ↔ m) ∨ (g ↔ c))

theorem force (m c : Prop) : ((∀ g : Prop, support «rav-nachman-b-yaakov» m c g → g) ↔ m ∧ c) := by
  unfold support at *
  constructor
  · intro f
    have a := f False
    grind
  · grind

theorem split (m c : Prop) : (support «rav-nachman-b-yaakov» m c True ∧ support «rav-nachman-b-yaakov» m c False) ↔ ¬(m ↔ c) := by
  unfold support at *
  grind

end Talmud.MiggoBarrier
