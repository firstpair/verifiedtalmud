import VerifiedTalmud.Catalog

namespace Talmud.FourteenthTiming
open Catalog
set_option autoImplicit false

def objection (p : Person) (s f v : Prop) := p=«rabbi-yonah» ∧ ((s → ¬f) ∧ (f → v))

theorem difficulty (s f v : Prop) (x : objection «rabbi-yonah» s f v) (h : s ∧ v) : ¬f ∧ ¬(v → f) := by
  unfold objection at *
  grind

theorem exception (s v : Prop) : (objection «rabbi-yonah» s False v ∧ ¬objection «rabbi-yonah» s True v) ↔ s ∨ ¬v := by
  unfold objection at *
  grind

end Talmud.FourteenthTiming
