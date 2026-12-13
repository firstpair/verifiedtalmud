import VerifiedTalmud.Catalog

namespace Talmud.RichestBasket
open Catalog

/- SOURCE: Jerusalem Talmud Shekalim 3:3:3.
MODELING: Compare the reported basket values in common monetary units with the third strictly richest. Count only the three baskets and exclude the remainder. -/

def richest (firstValue : Nat) (secondValue : Nat) (thirdValue : Nat) (total : Nat) := firstValue<thirdValue ∧ secondValue<thirdValue ∧ total=firstValue+secondValue+thirdValue

theorem aboveTheMean (firstValue : Nat) (secondValue : Nat) (thirdValue : Nat) (total : Nat) : richest firstValue secondValue thirdValue total → total+2≤3*thirdValue := by
  unfold richest at *
  grind

theorem majorityIsStronger (firstValue : Nat) (secondValue : Nat) (thirdValue : Nat) (total : Nat) : richest firstValue secondValue thirdValue total → (total<2*thirdValue ↔ firstValue+secondValue<thirdValue) := by
  unfold richest at *
  grind

end Talmud.RichestBasket
