import VerifiedTalmud.Catalog

namespace Talmud.MinorCounterexample
open Catalog
set_option autoImplicit false

def defense (m b r : Prop) := (¬(m ∧ b ∧ r))

theorem pressure (m b r : Prop) (x : defense m b r) (y : b) (z : r) : ¬m := by
  unfold defense at *
  grind

theorem timing (b r : Prop) : (defense False b r ∧ ¬ defense True b r) ↔ b ∧ r := by
  unfold defense at *
  grind

end Talmud.MinorCounterexample
