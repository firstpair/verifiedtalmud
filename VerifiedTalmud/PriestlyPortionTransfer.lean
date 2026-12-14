import VerifiedTalmud.Catalog

namespace Talmud.PriestlyPortionTransfer
open Catalog
set_option autoImplicit false

def shares (u v w : Nat) := (0<u ∧ v=2*u ∧ v+w=2*u)

theorem deprived (u v w : Nat) (x : shares u v w) : w=0 ∧ v-u=u-w := by
  unfold shares at *
  grind

theorem restore (u v w r : Nat) (x : shares u v w) (k : r≤v) : (v-r=w+r ↔ r=u) := by
  unfold shares at *
  grind

end Talmud.PriestlyPortionTransfer
