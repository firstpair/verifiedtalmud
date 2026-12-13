import VerifiedTalmud.Catalog

namespace Talmud.BeginningReserve
open Catalog

/- SOURCE: Jerusalem Talmud Maaser Sheni 5:5:6.
MODELING: The residual requirement following Yose son of Abun’s declaration formula. Track a positive remainder, not a prescribed fraction. -/

def valid (total : Nat) (separated : Nat) (rest : Nat) := total=separated+rest ∧ rest>0

theorem maximumGift (total : Nat) (separated : Nat) (rest : Nat) : valid total separated rest → separated<total := by
  unfold valid at *
  grind

theorem lastUnit (total : Nat) (separated : Nat) (rest : Nat) : valid total separated rest → (¬valid total (separated+1) (rest-1) ↔ rest=1) := by
  unfold valid at *
  grind

end Talmud.BeginningReserve
