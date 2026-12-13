import VerifiedTalmud.Catalog

namespace Talmud.AltarAxis
open Catalog

/- SOURCE: Yoma 16a:10.
MODELING: Judah’s centered thirty-two-cubit altar. Measure the two margins and courtyard span on the same axis. -/

def centered (p : Person) (left : Nat) (right : Nat) (total : Nat) := p=«rabbi-yehudah-b-ilai» ∧ left=right ∧ total=left+32+right

theorem determineMargin (left : Nat) (right : Nat) (total : Nat) : centered «rabbi-yehudah-b-ilai» left right total → total-32=2*left := by
  unfold centered at *
  grind

theorem centerCoordinate (left : Nat) (right : Nat) (total : Nat) : centered «rabbi-yehudah-b-ilai» left right total → 2*(left+16)=total := by
  unfold centered at *
  grind

end Talmud.AltarAxis
