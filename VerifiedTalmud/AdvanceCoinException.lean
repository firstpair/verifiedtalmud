import VerifiedTalmud.Catalog

namespace Talmud.AdvanceCoinException
open Catalog
set_option autoImplicit false

def defense (p : Person) (s r w : Prop) := p=«shmuel-(amora)» ∧ ((s → r) ∧ (w → r))

theorem objections (s r w : Prop) (x : defense «shmuel-(amora)» s r w) (y : ¬r) : ¬s ∧ ¬w := by
  unfold defense at *
  grind

theorem joint (s w : Prop) : (defense «shmuel-(amora)» s False w ↔ defense «shmuel-(amora)» s True w) ↔ ¬(s ∨ w) := by
  unfold defense at *
  grind

end Talmud.AdvanceCoinException
