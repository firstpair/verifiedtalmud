import VerifiedTalmud.Catalog

namespace Talmud.InterkindTithe
open Catalog
set_option autoImplicit false

def kinds (t r d : Prop) := ((d → ¬t) ∧ (d → (r → t)))

theorem shared (t r d : Prop) (x : kinds t r d) (q : d) : ¬t ∧ ¬r := by
  unfold kinds at *
  grind

theorem scope (t r : Prop) : (kinds t r False ∧ ¬kinds t r True) ↔ t ∨ r := by
  unfold kinds at *
  grind

end Talmud.InterkindTithe
