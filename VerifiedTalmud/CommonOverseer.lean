import VerifiedTalmud.Catalog

namespace Talmud.CommonOverseer
open Catalog

/- SOURCE: Jerusalem Talmud Chagigah 2:1:16.
MODELING: For Samuel bar Nahman’s exposition distinguish local oversight from one common overseer in a two-place, two-candidate illustration. -/

def localCoverage (firstA : Prop) (firstB : Prop) (secondA : Prop) (secondB : Prop) := (firstA ∨ firstB) ∧ (secondA ∨ secondB)

def common (p : Person) (firstA : Prop) (firstB : Prop) (secondA : Prop) (secondB : Prop) := p=«rabbi-shmuel-b-nahmani» ∧ ((firstA ∧ secondA) ∨ (firstB ∧ secondB))

theorem coverageDirection (firstA : Prop) (firstB : Prop) (secondA : Prop) (secondB : Prop) : common «rabbi-shmuel-b-nahmani» firstA firstB secondA secondB → localCoverage firstA firstB secondA secondB := by
  unfold localCoverage common at *
  grind

theorem converseFailure  : localCoverage True False False True ∧ ¬common «rabbi-shmuel-b-nahmani» True False False True := by
  unfold localCoverage common at *
  grind

end Talmud.CommonOverseer
