import VerifiedTalmud.Catalog

namespace Talmud.FestivalRoadBranches
open Catalog
set_option autoImplicit false

def contrast (p : Person) (a b : Nat) := p=«rabbi-meir» ∧ (a>0 ∧ b>0)

theorem before (a b : Nat) (x : contrast «rabbi-meir» a b) : 1<a+b ∧ ¬contrast «rabbi-meir» (a+b) 0 := by
  unfold contrast at *
  grind

theorem closure (a b k : Nat) (x : contrast «rabbi-meir» a b) : contrast «rabbi-meir» a (b-k) ↔ k<b := by
  unfold contrast at *
  grind

end Talmud.FestivalRoadBranches
