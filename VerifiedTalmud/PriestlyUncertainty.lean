import VerifiedTalmud.Catalog

namespace Talmud.PriestlyUncertainty
open Catalog

/- SOURCE: Yevamot 100b:7.
MODELING: Use Samuel’s ten candidates of known priestly status. Distinguish their common attribute from uniqueness of paternity. Count exclusions of distinct candidates, retaining at least one. -/

def caseCount (p : Person) (candidates : Nat) (excluded : Nat) := p=«shmuel-(amora)» ∧ excluded≤9 ∧ candidates+excluded=10

theorem identificationThreshold (candidates : Nat) (excluded : Nat) : caseCount «shmuel-(amora)» candidates excluded → (candidates=1 ↔ excluded=9) := by
  unfold caseCount at *
  grind

theorem insufficientNarrowing (candidates : Nat) (excluded : Nat) : caseCount «shmuel-(amora)» candidates excluded → (excluded>5 ∧ candidates>1 ↔ 6≤excluded ∧ excluded≤8) := by
  unfold caseCount at *
  grind

end Talmud.PriestlyUncertainty
