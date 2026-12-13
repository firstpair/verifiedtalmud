import VerifiedTalmud.Catalog

namespace Talmud.SingularReversal
open Catalog

/- SOURCE: Sanhedrin 105b:19.
MODELING: Use Rabbi Abba bar Kahana's singular exception reading. Count synagogues and study houses together as the one exempt theme, with one reversal for each remaining theme. No count of buildings inferred. -/

def reading (p : Person) (otherCount : Nat) (total : Nat) (reverted : Nat) := p=«rebbi-abba-b-kahana» ∧ total=otherCount+1 ∧ reverted=otherCount

def plural (otherCount : Nat) (total : Nat) := total=otherCount+2

theorem oneSurvivingTheme (otherCount : Nat) (total : Nat) (reverted : Nat) : reading «rebbi-abba-b-kahana» otherCount total reverted → reverted<total ∧ total-reverted=1 := by
  unfold reading at *
  grind

theorem whatSeparateCountingChanges (otherCount : Nat) (total : Nat) (reverted : Nat) : reading «rebbi-abba-b-kahana» otherCount total reverted → ¬plural otherCount total ∧ plural otherCount (total+1) := by
  unfold reading plural at *
  grind

end Talmud.SingularReversal
