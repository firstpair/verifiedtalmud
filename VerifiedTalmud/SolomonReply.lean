import VerifiedTalmud.Catalog

namespace Talmud.SolomonReply
open Catalog
set_option autoImplicit false

def decrees (s g t : Nat) := (s≤t ∧ t<g)

theorem order (s g t : Nat) (x : decrees s g t) : s<g ∧ ¬decrees g s t := by
  unfold decrees at *
  grind

theorem space (s g t : Nat) (x : decrees s g t) : (decrees s g (t+1) ∨ t+1=g) ∧ (decrees s g (g-1)) := by
  unfold decrees at *
  grind

end Talmud.SolomonReply
