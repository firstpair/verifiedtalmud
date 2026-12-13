import VerifiedTalmud.Catalog

namespace Talmud.UnlistedBars
open Catalog

/- SOURCE: Jerusalem Talmud Yevamot 9:3:2.
MODELING: Jonah’s challenge to reading Rabbi’s classifications as exhaustive. Count distinct omitted examples that satisfy the heading. The three cited examples motivate the test, without claiming a complete count. -/

def fails (p : Person) (found : Nat) (dismissed : Nat) := p=«rabbi-yonah» ∧ (dismissed<found)

theorem criterion (found : Nat) (dismissed : Nat) (h : found=3) (k : dismissed≤2) : fails «rabbi-yonah» found dismissed := by
  unfold fails at *
  grind

theorem consequence (found : Nat) (dismissed : Nat) : ¬fails «rabbi-yonah» found dismissed ∧ fails «rabbi-yonah» (found+1) dismissed ↔ found=dismissed := by
  unfold fails at *
  grind

end Talmud.UnlistedBars
