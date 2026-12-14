import VerifiedTalmud.Catalog

namespace Talmud.RecallOfEldest
open Catalog
set_option autoImplicit false

def explains (r w : Prop) := (r ∨ ¬w)

theorem available (r w : Prop) (h : explains r w) (k : w) : r ∧ explains r False := by
  unfold explains at *
  grind

theorem ambiguous : explains True False ∧ explains False False := by
  unfold explains at *
  grind

end Talmud.RecallOfEldest
