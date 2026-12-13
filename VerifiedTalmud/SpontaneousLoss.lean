import VerifiedTalmud.Catalog

namespace Talmud.SpontaneousLoss
open Catalog
set_option autoImplicit false

def support (p : Person) (s a : Prop) := p=«rava» ∧ s ∧ a

theorem loss (s a : Prop) : ¬support «rava» s a ↔ ¬s ∨ ¬a := by
  unfold support at *
  grind

theorem distinguish (s a : Prop) (x : s ∨ a) : ¬support «rava» s a ↔ ¬(s ↔ a) := by
  unfold support at *
  grind

end Talmud.SpontaneousLoss
