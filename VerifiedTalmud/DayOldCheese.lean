import VerifiedTalmud.Catalog

namespace Talmud.DayOldCheese
open Catalog

/- SOURCE: Shabbat 134a:11.
MODELING: Read the reply about even one-day cheese as a threshold of excellence rather than a comparative ranking. Treat the two qualities as arbitrary ordinal scores, without judging preparation law. -/

def excellent (fresh : Nat) (threshold : Nat) := threshold≤fresh

def preferred (fresh : Nat) (mature : Nat) := mature<fresh

theorem roomForImprovement (fresh : Nat) (threshold : Nat) : excellent fresh threshold → ∃ n, fresh<n ∧ excellent n threshold := by
  unfold excellent
  intro h
  exact ⟨fresh+1, by grind⟩

theorem whenRankingFollows (mature : Nat) (threshold : Nat) : (∀ n, excellent n threshold → preferred n mature) ↔ mature<threshold := by
  unfold excellent preferred
  constructor
  · intro h; exact h threshold (by grind)
  · grind

end Talmud.DayOldCheese
