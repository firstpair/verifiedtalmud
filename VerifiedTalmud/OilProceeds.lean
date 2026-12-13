import VerifiedTalmud.Catalog

namespace Talmud.OilProceeds
open Catalog

/- SOURCE: Jerusalem Talmud Sheviit 7:1:11.
MODELING: Count units of original Sabbatical oil and replacement oil bought with proceeds under Meir’s rule for lighting. Do not merge the direct barter case. -/

def stock (p : Person) (original : Nat) (usable : Nat) := p=«rabbi-meir» ∧ usable=original

theorem lossCriterion (original : Nat) (replacement : Nat) (usable : Nat) : stock «rabbi-meir» original usable → (usable<original+replacement ↔ 0<replacement) := by
  unfold stock at *
  grind

theorem equalLots (original : Nat) (replacement : Nat) (usable : Nat) : stock «rabbi-meir» original usable → (original+replacement=2*usable ↔ original=replacement) := by
  unfold stock at *
  grind

end Talmud.OilProceeds
