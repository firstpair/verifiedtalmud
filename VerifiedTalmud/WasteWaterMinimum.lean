import VerifiedTalmud.Catalog

namespace Talmud.WasteWaterMinimum
open Catalog

/- SOURCE: Shabbat 78a:6.
MODELING: Count the quarter-log in positive integral units and restrict to carrying discarded water in the stated domain. Contrast the agreed threshold with the separate any-positive-amount rule. -/

def quarterRule (p : Person) (amount : Nat) (quarter : Nat) := p=«shimon-bar-yochai» ∧ 0<quarter ∧ quarter≤amount

def anyAmount (amount : Nat) := 0<amount

theorem gapBetweenTests (amount : Nat) (quarter : Nat) : 0<quarter → (anyAmount amount ∧ ¬quarterRule «shimon-bar-yochai» amount quarter ↔ 0<amount ∧ amount<quarter) := by
  unfold quarterRule anyAmount at *
  grind

theorem repairByAddition (amount : Nat) (quarter : Nat) (extra : Nat) : amount<quarter → (quarterRule «shimon-bar-yochai» (amount+extra) quarter ↔ quarter-amount≤extra) := by
  unfold quarterRule at *
  grind

end Talmud.WasteWaterMinimum
