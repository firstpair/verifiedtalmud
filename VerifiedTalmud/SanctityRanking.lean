import VerifiedTalmud.Catalog

namespace Talmud.SanctityRanking
open Catalog

/- SOURCE: Horayot 12b:22.
MODELING: Model the school’s priority rule for a single shared honor. Rank increases with sanctity and a smaller position means earlier. -/

def ordered (high : Nat) (middle : Nat) (low : Nat) := high>middle ∧ middle>low

def honor (high : Nat) (middle : Nat) (low : Nat) (a : Nat) (b : Nat) (c : Nat) := (high>middle → a<b) ∧ (middle>low → b<c)

theorem necessaryGap (high : Nat) (middle : Nat) (low : Nat) (a : Nat) (b : Nat) (c : Nat) : ordered high middle low → honor high middle low a b c → a+2≤c := by
  unfold ordered honor at *
  grind

theorem forcedInterveningPlace (high : Nat) (middle : Nat) (low : Nat) (a : Nat) (b : Nat) (c : Nat) : ordered high middle low → c=a+2 → (honor high middle low a b c ↔ b=a+1) := by
  unfold ordered honor at *
  grind

end Talmud.SanctityRanking
