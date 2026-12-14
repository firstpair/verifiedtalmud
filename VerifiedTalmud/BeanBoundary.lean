import VerifiedTalmud.Catalog

namespace Talmud.BeanBoundary
open Catalog

/- SOURCE: Niddah 58b:24.
MODELING: Represent the two ways of grouping an equal measure. The result concerns the numerical side of the comparison only. -/

def huna (p : Person) (size : Nat) (bean : Nat) := p=«rav-huna» ∧ bean≤size

def hisda (p : Person) (size : Nat) (bean : Nat) := p=«rav-chisda» ∧ bean<size

theorem boundaryDetermination (size : Nat) (bean : Nat) : ¬(huna «rav-huna» size bean ↔ hisda «rav-chisda» size bean) ↔ size=bean := by
  unfold huna hisda at *
  grind

theorem discreteOffset (size : Nat) (bean : Nat) : hisda «rav-chisda» size bean ↔ huna «rav-huna» size (bean+1) := by
  unfold huna hisda at *
  grind

end Talmud.BeanBoundary
