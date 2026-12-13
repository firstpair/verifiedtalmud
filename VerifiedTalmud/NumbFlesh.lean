import VerifiedTalmud.Catalog

namespace Talmud.NumbFlesh
open Catalog
set_option autoImplicit false

def distinguish (d n : Prop) := (d ∧ ¬n)

theorem subjects (d n : Prop) (h : distinguish d n) : ¬(d → n) ∧ ¬(d ↔ n) := by
  unfold distinguish at *
  grind

theorem collapse (d n : Prop) (x : d ↔ n) : ¬distinguish d n ∧ ¬distinguish n d := by
  unfold distinguish at *
  grind

end Talmud.NumbFlesh
