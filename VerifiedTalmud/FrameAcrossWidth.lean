import VerifiedTalmud.Catalog

namespace Talmud.FrameAcrossWidth
open Catalog

/- SOURCE: Jerusalem Talmud Eruvin 1:1:21.
MODELING: Compare the broad transmitted frame rule with a reading that withholds this exception in light of Rav's correction. This tests only the ten-cubit width obstacle, without determining every doorway's status. -/

def recitation (width : Nat) (cubit : Nat) (frame : Prop) := width≤10*cubit ∨ frame

def correction (p : Person) (width : Nat) (cubit : Nat) := p=rav ∧ width≤10*cubit

theorem extraPermission (width : Nat) (cubit : Nat) (frame : Prop) : recitation width cubit frame ∧ ¬correction rav width cubit ↔ frame ∧ 10*cubit<width := by
  unfold recitation correction at *
  grind

theorem firstDisputedWidth (width : Nat) (cubit : Nat) (frame : Prop) : recitation width cubit frame → ¬correction rav width cubit → correction rav (width-1) cubit → width=10*cubit+1 ∧ frame := by
  unfold recitation correction at *
  grind

end Talmud.FrameAcrossWidth
