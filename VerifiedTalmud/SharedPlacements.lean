import VerifiedTalmud.Catalog

namespace Talmud.SharedPlacements
open Catalog

/- SOURCE: Zevachim 75a:5–6.
MODELING: In Rava’s mixed-cup example compare a single placement sufficient after the fact and the prescribed four. Test both counts as minima, without classifying excess placements. -/

def partialCount (p : Person) (n : Nat) := p=rava ∧ (1≤n ∧ ¬4≤n)

theorem criterion (n : Nat) (h : partialCount rava n) : 1≤4-n ∧ 4-n≤3 := by
  unfold partialCount at *
  grind

theorem consequence (n : Nat) (h : partialCount rava n) (more : Nat) : ¬partialCount rava (n+more) ↔ 4-n≤more := by
  unfold partialCount at *
  grind

end Talmud.SharedPlacements
