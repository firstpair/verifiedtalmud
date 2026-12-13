import VerifiedTalmud.Catalog

namespace Talmud.MajorityScope
open Catalog
set_option autoImplicit false

def reading (p : Person) (y m e : Prop) := p=«rav» ∧ ((m ↔ y ∨ e) ∧ ¬y)

theorem exceptional (y m e : Prop) (x : reading «rav» y m e) : (m ↔ e) ∧ (m → ¬(m ↔ y)) := by
  unfold reading at *
  grind

theorem symmetry (y m e n f : Prop) (x : reading «rav» y m e) (z : reading «rav» y n f) : (¬(m ↔ n) ↔ ¬(e ↔ f)) := by
  unfold reading at *
  grind

end Talmud.MajorityScope
