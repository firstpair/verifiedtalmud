import VerifiedTalmud.Catalog

namespace Talmud.LeastRestriction
open Catalog
set_option autoImplicit false

def priority (t h c s : Nat) := (t<h ∧ s<c)

theorem independent (t h c s : Nat) (x : priority t h c s) : ¬priority h t c s ∧ ¬priority t h s c := by
  unfold priority at *
  grind

theorem openPair (k : Nat) : priority k (k+1) (k+3) (k+2) ∧ priority (k+2) (k+3) (k+1) k := by
  unfold priority at *
  grind

end Talmud.LeastRestriction
