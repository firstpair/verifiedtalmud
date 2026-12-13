import VerifiedTalmud.Catalog

namespace Talmud.CourtyardUnion
open Catalog

/- SOURCE: Eruvin 91b:9–10.
MODELING: Shimon’s own position treats the relevant spaces as one whether residents combined or not. Compare his narrower proposed concession to the Rabbis, which they reject. Count cases needing the stronger view. -/

def concessionSuffices (p : Person) (combined : Nat) (separateCases : Nat) := p=«shimon-bar-yochai» ∧ (combined+separateCases=separateCases)

theorem criterion (combined : Nat) (separateCases : Nat) : ¬concessionSuffices «shimon-bar-yochai» combined separateCases ↔ combined>0 := by
  unfold concessionSuffices at *
  grind

theorem consequence (combined : Nat) (separateCases : Nat) (n : Nat) : concessionSuffices «shimon-bar-yochai» combined (separateCases+n) ↔ concessionSuffices «shimon-bar-yochai» combined separateCases := by
  unfold concessionSuffices at *
  grind

end Talmud.CourtyardUnion
