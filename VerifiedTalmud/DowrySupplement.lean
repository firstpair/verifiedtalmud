import VerifiedTalmud.Catalog

namespace Talmud.DowrySupplement
open Catalog

/- SOURCE: Ketubot 68a:7.
MODELING: Under the stated right on reaching majority, model recovery of the unpaid balance with the earlier commitment credited and no negative payment. -/

def balance (promised : Nat) (proper : Nat) (extra : Nat) := extra=proper-promised

theorem twoSmallCommitments (proper : Nat) : 100≤proper → ∀ x y : Nat, balance 50 proper x → balance 100 proper y → x=y+50 := by
  unfold balance at *
  grind

theorem whenTheDistinctionDisappears (proper : Nat) : ∀ x y : Nat, balance 50 proper x → balance 100 proper y → (x=y ↔ proper≤50) := by
  unfold balance at *
  grind

end Talmud.DowrySupplement
