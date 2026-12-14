import VerifiedTalmud.Catalog

namespace Talmud.DoubleRecoveryQuestion
open Catalog
set_option autoImplicit false

def bar (p : Person) (d m : Prop) := p=«rava» ∧ (¬(d ∧ m))

theorem either (d m : Prop) (x : bar «rava» d m) (h : d ∨ m) : (m ↔ ¬d) ∧ (d ↔ ¬m) := by
  unfold bar at *
  grind

theorem limit (m : Prop) (y : ¬m) : bar «rava» False m ∧ bar «rava» True m := by
  unfold bar at *
  grind

end Talmud.DoubleRecoveryQuestion
