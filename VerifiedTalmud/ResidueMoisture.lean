import VerifiedTalmud.Catalog

namespace Talmud.ResidueMoisture
open Catalog
set_option autoImplicit false

def dispute (p : Person) (r w : Prop) := p=«rabbi-meir» ∧ (¬r ∨ ¬w)

theorem wetness (r w : Prop) : (dispute «rabbi-meir» r w ∧ ¬dispute «rabbi-meir» r True) ↔ r ∧ ¬w := by
  unfold dispute at *
  grind

theorem classify (r w : Prop) : (dispute «rabbi-meir» r w ↔ dispute «rabbi-meir» (¬r) w) ↔ ¬w := by
  unfold dispute at *
  grind

end Talmud.ResidueMoisture
