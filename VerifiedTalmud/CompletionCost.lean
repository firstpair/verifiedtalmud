import VerifiedTalmud.Catalog

namespace Talmud.CompletionCost
open Catalog

/- SOURCE: Bava Metzia 77a:10–11.
MODELING: Use Dosa's residual valuation while completion cost stays within the original fee. Count in dinars, taking two sela as eight dinars and the cited shekel as two. -/

def balance (p : Person) (total : Nat) (cost : Nat) (wage : Nat) := p=«rabbi-dosa» ∧ wage+cost=total

theorem remainingShare (total : Nat) (cost : Nat) (wage : Nat) : balance «rabbi-dosa» total cost wage → total=8 → (wage=2 ↔ cost=6) := by
  unfold balance at *
  grind

theorem marginalBurden (total : Nat) (cost wage more newWage : Nat) : balance «rabbi-dosa» total cost wage → balance «rabbi-dosa» total (cost+more) newWage → newWage+more=wage ∧ more≤wage := by
  unfold balance at *
  grind

end Talmud.CompletionCost
