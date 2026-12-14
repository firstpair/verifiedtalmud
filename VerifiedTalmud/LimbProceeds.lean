import VerifiedTalmud.Catalog

namespace Talmud.LimbProceeds
open Catalog

/- SOURCE: Chullin 69b:6–7.
MODELING: Compare the monetary remainder under Meir's reading with no ordinary remainder if the dedication extends to the whole under Yose. Assume exact division by value. -/

def partialRule (p : Person) (total : Nat) (limb : Nat) (ordinary : Nat) := p=«rabbi-meir» ∧ ordinary+limb=total

def whole (p : Person) (ordinary : Nat) := p=«rabbi-yose-b-chalafta» ∧ ordinary=0

theorem agreementPoint (total : Nat) (limb : Nat) (ordinary : Nat) : partialRule «rabbi-meir» total limb ordinary → (whole «rabbi-yose-b-chalafta» ordinary ↔ limb=total) := by
  unfold partialRule whole at *
  grind

theorem positiveRemainder (total : Nat) (limb : Nat) (ordinary : Nat) : partialRule «rabbi-meir» total limb ordinary → ∀ n : Nat, partialRule «rabbi-meir» (total+n) limb (ordinary+n) := by
  unfold partialRule at *
  grind

end Talmud.LimbProceeds
