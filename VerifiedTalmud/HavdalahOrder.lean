import VerifiedTalmud.Catalog

namespace Talmud.HavdalahOrder
open Catalog

/- SOURCE: Jerusalem Talmud Berakhot 5:2:11.
MODELING: Index distinct readings of the blessing formula and separation by recital positions. Compare Yudan's order with Isaac bar Eleazar's in the context of Rabbi's knowledge prerequisite. Do not equate intellectual knowledge with recital order. -/

def firstOrder (formula : Nat) (separation : Nat) := formula<separation

def reverseOrder (formula : Nat) (separation : Nat) := separation<formula

theorem exclusiveCoverage (formula : Nat) (separation : Nat) : (firstOrder formula separation ∨ reverseOrder formula separation) ∧ ¬(firstOrder formula separation ∧ reverseOrder formula separation) ↔ formula≠separation := by
  unfold firstOrder reverseOrder at *
  grind

theorem interveningWords (formula : Nat) (separation : Nat) : firstOrder formula separation → (∃ t : Nat, formula<t ∧ t<separation) → 2≤separation-formula := by
  unfold firstOrder at *
  grind

end Talmud.HavdalahOrder
