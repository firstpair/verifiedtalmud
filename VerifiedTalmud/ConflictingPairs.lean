import VerifiedTalmud.Catalog

namespace Talmud.ConflictingPairs
open Catalog
set_option autoImplicit false

def baraita (m d : Prop) := ((d ↔ m))

theorem different (d e : Prop) (x : baraita False d) (y : baraita True e) : ¬d ∧ e ∧ ¬(d ↔ e) := by
  unfold baraita at *
  grind

theorem inverse (m n d e : Prop) (x : baraita m d) (y : baraita n e) (h : ¬d ∧ e) : ¬m ∧ n := by
  unfold baraita at *
  grind

end Talmud.ConflictingPairs
