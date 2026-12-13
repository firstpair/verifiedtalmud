import VerifiedTalmud.Catalog

namespace Talmud.TwoHairs
open Catalog

/- SOURCE: Avodah Zarah 24a:13.
MODELING: Isolate the two-hair disqualification. The established herd rationale is not a numerical guarantee. -/

def passes (count : Nat) := count<2

theorem transition (count : Nat) : passes count ∧ ¬passes (count+1) ↔ count=1 := by
  unfold passes at *
  grind

theorem residualAllowance (count : Nat) (added : Nat) : passes count → (passes (count+added) ↔ added≤1-count) := by
  unfold passes at *
  grind

end Talmud.TwoHairs
