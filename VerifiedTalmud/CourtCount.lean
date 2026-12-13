import VerifiedTalmud.Catalog

namespace Talmud.CourtCount
open Catalog
set_option autoImplicit false

def quorum (p : Person) (j v : Nat) := p=«rabbi-yishmael-b-elisha» ∧ j=23 ∧ 2*v>j

theorem minimum (j v : Nat) (x : quorum «rabbi-yishmael-b-elisha» j v) : 12≤v ∧ j-v≤11 := by
  unfold quorum at *
  grind

theorem pivotal (v : Nat) : quorum «rabbi-yishmael-b-elisha» 23 (v+1) ∧ ¬quorum «rabbi-yishmael-b-elisha» 23 v ↔ v=11 := by
  unfold quorum at *
  grind

end Talmud.CourtCount
