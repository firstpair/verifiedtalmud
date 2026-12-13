import VerifiedTalmud.Catalog

namespace Talmud.ShadeOffset
open Catalog

/- SOURCE: Avodah Zarah 48b:17–18.
MODELING: The alternative to reversing the reports uses the foliage and shade analogy. Compare commensurable crop values. -/

def balance (gain : Nat) (loss : Nat) (beforeValue : Nat) (afterValue : Nat) := afterValue+loss=beforeValue+gain

theorem netBenefit (gain : Nat) (loss : Nat) (beforeValue : Nat) (afterValue : Nat) : balance gain loss beforeValue afterValue → (beforeValue<afterValue ↔ loss<gain) := by
  unfold balance at *
  grind

theorem residualDecline (gain : Nat) (loss : Nat) (beforeValue : Nat) (afterValue : Nat) : balance gain loss beforeValue afterValue → gain≤loss → beforeValue-afterValue=loss-gain := by
  unfold balance at *
  grind

end Talmud.ShadeOffset
