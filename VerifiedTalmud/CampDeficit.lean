import VerifiedTalmud.Catalog

namespace Talmud.CampDeficit
open Catalog
set_option autoImplicit false

def reading (p : Person) (n t : Nat) := p=«abaye» ∧ (n=t+10000 ∨ n=t+1000 ∨ n=t+100 ∨ n=t+1)

theorem separation (n t u : Nat) (h : reading «abaye» n t) (k : reading «abaye» n u) (d : t<u) : 99≤u-t ∧ u-t≤9999 := by
  unfold reading at *
  grind

theorem recover (n t : Nat) (h : reading «abaye» n t) (b : n<t+1000) : n=t+100 ∨ n=t+1 := by
  unfold reading at *
  grind

end Talmud.CampDeficit
