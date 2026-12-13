import VerifiedTalmud.Catalog

namespace Talmud.BurialDignity
open Catalog

/- SOURCE: Ketubot 48a:9–10.
MODELING: Read the correction of Rav Huna's report as imposing two dignity floors in a common ordered scale. No upper bound presumed. -/

def floors (p : Person) (his : Nat) (hers : Nat) (rank : Nat) := p=«rav-huna» ∧ his≤rank ∧ hers≤rank

theorem whenHisRankSuffices (his : Nat) (hers : Nat) : floors «rav-huna» his hers his ↔ hers≤his := by
  unfold floors at *
  grind

theorem leastAdmissibleRank (his : Nat) (hers : Nat) (rank : Nat) : floors «rav-huna» his hers rank ↔ max his hers≤rank := by
  unfold floors
  rw [Nat.max_le]
  simp

end Talmud.BurialDignity
