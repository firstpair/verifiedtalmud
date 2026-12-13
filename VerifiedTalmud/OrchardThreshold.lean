import VerifiedTalmud.Catalog

namespace Talmud.OrchardThreshold
open Catalog

/- SOURCE: Jerusalem Talmud Sotah 8:5:1–4.
MODELING: Compare the five-fruit-tree extension with the vineyard-only position attributed by Yohanan to Eliezer ben Jacob. Keep the redemption condition and omit the separate grafting question. -/

def orchardThreshold (p : Person) (vineyard : Prop) (fruit : Nat) (redeemable : Prop) := p=«rabbi-yochanan-b-napacha» ∧ (redeemable ∧ ¬vineyard ∧ 5≤fruit)

theorem criterion (vineyard : Prop) (fruit : Nat) (redeemable : Prop) : ¬orchardThreshold «rabbi-yochanan-b-napacha» vineyard fruit redeemable ∧ orchardThreshold «rabbi-yochanan-b-napacha» vineyard (fruit+1) redeemable ↔ fruit=4 ∧ redeemable ∧ ¬vineyard := by
  unfold orchardThreshold at *
  grind

theorem consequence (redeemable : Prop) : ¬orchardThreshold «rabbi-yochanan-b-napacha» False 0 redeemable ∧ (orchardThreshold «rabbi-yochanan-b-napacha» False 5 redeemable ↔ redeemable) := by
  unfold orchardThreshold at *
  grind

end Talmud.OrchardThreshold
