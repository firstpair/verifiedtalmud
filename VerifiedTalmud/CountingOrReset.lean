import VerifiedTalmud.Catalog

namespace Talmud.CountingOrReset
open Catalog

/- SOURCE: Niddah 37b:6–7.
MODELING: Contrast noncredit under Abaye's citation with the reset attributed to Eliezer in Rava's reply. Assume otherwise countable days, with fewer than seven accrued. Compare remaining credit required. -/

def pause (p : Person) (accrued : Nat) (remaining : Nat) := p=abaye ∧ remaining+accrued=7

def reset (p : Person) (remaining : Nat) := p=Person.eliezer ∧ remaining=7

theorem practicalDelay (accrued : Nat) (period : Nat) (remaining : Nat) : accrued<7 → accrued+period≥7 → pause abaye accrued remaining → 0<remaining ∧ remaining≤period := by
  unfold pause at *
  grind

theorem extraCostOfReset (accrued : Nat) (remaining : Nat) : pause abaye accrued remaining → ∀ n : Nat, reset Person.eliezer n → n-remaining=accrued := by
  unfold pause reset at *
  grind

end Talmud.CountingOrReset
