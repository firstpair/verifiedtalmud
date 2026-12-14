import VerifiedTalmud.Catalog

namespace Talmud.ShevatConsensus
open Catalog

/- SOURCE: Rosh Hashanah 8a:3.
MODELING: Count the three agreed firsts and at most one disputed first of Shevat. The disputed flag counts inclusion, not votes for a school. -/

def countRule (agreed : Nat) (additional : Nat) (total : Nat) := agreed=3 ∧ additional≤1 ∧ total=agreed+additional

theorem possibleTotals (agreed : Nat) (additional : Nat) (total : Nat) : countRule agreed additional total → total=3 ∨ total=4 := by
  unfold countRule at *
  grind

theorem recoveringInclusion (agreed : Nat) (additional : Nat) (total : Nat) : countRule agreed additional total → ∀ a n : Nat, countRule agreed a n → n≠total → n=total+1 ∨ total=n+1 := by
  unfold countRule at *
  grind

end Talmud.ShevatConsensus
