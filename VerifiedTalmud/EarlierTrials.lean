import VerifiedTalmud.Catalog

namespace Talmud.EarlierTrials
open Catalog

/- SOURCE: Sanhedrin 89b:10.
MODELING: Model Rabbi Shimon bar Abba's parable by counting earlier successful trials and one further test. The rhetorical fear concerns reassessment, not erasure of earlier events. -/

def trials (p : Person) (previous : Nat) (passed : Nat) (total : Nat) (successes : Nat) := p=«rabbi-shimon-b-abba» ∧ passed=previous ∧ 1<previous ∧ total=previous+1 ∧ (successes=passed ∨ successes=passed+1)

theorem onePossibleShortfall (previous : Nat) (passed : Nat) (total : Nat) (successes : Nat) : trials «rabbi-shimon-b-abba» previous passed total successes → successes<total → successes+1=total := by
  unfold trials at *
  grind

theorem earlierMajority (previous : Nat) (passed : Nat) (total : Nat) (successes : Nat) : trials «rabbi-shimon-b-abba» previous passed total successes → total<2*successes := by
  unfold trials at *
  grind

end Talmud.EarlierTrials
