import VerifiedTalmud.Catalog

namespace Talmud.RankingOrQuantity
open Catalog

/- SOURCE: Pesachim 32b:12–13.
MODELING: Use the quantity distinction in the proposed reply to Nahman bar Yitzhak. Restrict to the subthreshold meila case satisfying its other conditions. Leave subsequent criticism open. -/

def test (amount : Nat) (olive : Nat) (meila : Prop) (liable : Prop) := amount<olive ∧ (liable ↔ meila)

def ordinary (amount : Nat) (olive : Nat) := olive≤amount

theorem maximumGap (amount : Nat) (olive : Nat) (meila : Prop) (liable : Prop) : test amount olive meila liable → liable → meila ∧ ¬ordinary amount olive ∧ 1≤olive-amount := by
  unfold test ordinary at *
  grind

theorem recoveringTheThreshold (amount : Nat) (olive : Nat) (meila : Prop) (liable : Prop) : test amount olive meila liable → ∀ n : Nat, (ordinary (amount+n) olive ↔ olive-amount≤n) := by
  unfold test ordinary at *
  grind

end Talmud.RankingOrQuantity
