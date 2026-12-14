import VerifiedTalmud.Catalog

namespace Talmud.MourningBands
open Catalog

/- SOURCE: Moed Katan 27b:15.
MODELING: Use one-based days with inclusive endpoints for weeping, eulogy and the longer restriction. -/

def cry (day : Nat) := day≤3

def eulogy (day : Nat) := day≤7

def longer (day : Nat) := day≤30

theorem middleInterval (day : Nat) : eulogy day ∧ ¬cry day ↔ 4≤day ∧ day≤7 := by
  unfold cry eulogy at *
  grind

theorem remainingDuration (day : Nat) : longer day → ¬eulogy day → 1≤31-day ∧ 31-day≤23 := by
  unfold eulogy longer at *
  grind

end Talmud.MourningBands
