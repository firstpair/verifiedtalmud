import VerifiedTalmud.Catalog

namespace Talmud.CallingAndCounsel
open Catalog

/- SOURCE: Yevamot 101b:6–7.
MODELING: Undo the hypothetical additions to recover the two underlying counts. Each plural counted numerically would add a pair. The answer instead allocates the two phrases to direct summons and counsel. -/

def addition (p : Person) (judges : Nat) (other : Nat) (base : Nat) (ordinary : Nat) (phrases : Nat) := p=«rabbi-yehudah-b-ilai» ∧ judges=base+2*phrases ∧ other=ordinary+2*phrases

theorem reconstructingTheCounts (base : Nat) (ordinary : Nat) : addition «rabbi-yehudah-b-ilai» 9 7 base ordinary 2 → base=5 ∧ ordinary=3 := by
  unfold addition at *
  grind

theorem fixedDifference (judges : Nat) (other : Nat) (base : Nat) (ordinary : Nat) (phrases : Nat) : addition «rabbi-yehudah-b-ilai» judges other base ordinary phrases → (judges=other+2 ↔ base=ordinary+2) := by
  unfold addition at *
  grind

end Talmud.CallingAndCounsel
