import VerifiedTalmud.Catalog

namespace Talmud.RendingChallenge
open Catalog
set_option autoImplicit false

def objection (r s : Prop) := ((r → s) ∧ ¬s)

theorem consequence (r s : Prop) (h : objection r s) : ¬r ∧ ¬objection True s := by
  unfold objection at *
  grind

theorem cost (r s : Prop) (h : r) (x : ¬s) : ¬(r → s) ∧ ¬objection r s := by
  unfold objection at *
  grind

end Talmud.RendingChallenge
