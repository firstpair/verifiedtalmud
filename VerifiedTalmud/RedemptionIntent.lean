import VerifiedTalmud.Catalog

namespace Talmud.RedemptionIntent
open Catalog

/- SOURCE: Jerusalem Talmud Gittin 4:4:1–2.
MODELING: Rabban Shimon ben Gamliel's outcome and the first opinion under the two redemption intents, restricted to a redeemed captive. -/

def both (p : Person) (redeemed : Prop) (serves : Prop) := p=«rabban-shimon-b-gamliel-(ii)» ∧ redeemed ∧ serves

def splitRule (redeemed : Prop) (serviceIntent : Prop) (serves : Prop) := redeemed ∧ (serves ↔ serviceIntent)

theorem agreementCondition (redeemed : Prop) (serviceIntent : Prop) (serves : Prop) : redeemed → (both «rabban-shimon-b-gamliel-(ii)» redeemed serves ∧ splitRule redeemed serviceIntent serves ↔ serviceIntent ∧ serves) := by
  unfold both splitRule at *
  grind

theorem freedomIntent (redeemed : Prop) (serviceIntent : Prop) (serves : Prop) : redeemed → ¬serviceIntent → (both «rabban-shimon-b-gamliel-(ii)» redeemed serves ↔ ¬splitRule redeemed serviceIntent serves) := by
  unfold both splitRule at *
  grind

end Talmud.RedemptionIntent
