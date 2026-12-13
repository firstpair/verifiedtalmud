import VerifiedTalmud.Catalog

namespace Talmud.WarningEpisodes
open Catalog

/- SOURCE: Jerusalem Talmud Makkot 3:7:1.
MODELING: Assume one initial continuous episode and only count subsequent qualified renewals after distinct warnings. In the garment example a renewal includes removal and fresh wearing. The numerical extension assumes the same counting rule for each independent episode. -/

def counts (events : List Bool) := 1 + events.count true

theorem append (a b : List Bool) : counts (a++b)+1 = counts a + counts b := by
  simp [counts,List.count_append]; omega

theorem bound (xs : List Bool) : counts xs ≤ 1+xs.length := by
  unfold counts
  exact Nat.add_le_add_left (List.count_le_length) 1

theorem same (n : Nat) : counts (List.replicate n false) = 1 := by
  unfold counts
  induction n with
  | zero => simp
  | succ n h => simp [List.replicate_succ,h]

end Talmud.WarningEpisodes
