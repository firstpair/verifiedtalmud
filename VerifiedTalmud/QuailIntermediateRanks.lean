import VerifiedTalmud.Catalog

namespace Talmud.QuailIntermediateRanks
open Catalog

/- SOURCE: Yoma 75b:7.
MODELING: Read the four kinds as distinct ranks one through four, with the best and worst fixed by Hanan bar Rava. This no-tie assumption is explicit. No preference between the middle kinds is stated. -/

def ranking (best : Nat) (kivli : Nat) (pasyoni : Nat) (worst : Nat) := best=1 ∧ worst=4 ∧ best<kivli ∧ kivli<worst ∧ best<pasyoni ∧ pasyoni<worst ∧ kivli≠pasyoni

theorem middleSum (best : Nat) (kivli : Nat) (pasyoni : Nat) (worst : Nat) : ranking best kivli pasyoni worst → kivli+pasyoni=5 := by
  unfold ranking at *
  grind

theorem undecidedOrder (best : Nat) (kivli : Nat) (pasyoni : Nat) (worst : Nat) : ranking best kivli pasyoni worst → ranking best pasyoni kivli worst ∧ (kivli<pasyoni ↔ ¬pasyoni<kivli) := by
  unfold ranking at *
  grind

end Talmud.QuailIntermediateRanks
