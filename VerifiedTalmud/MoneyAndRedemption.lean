import VerifiedTalmud.Catalog

namespace Talmud.MoneyAndRedemption
open Catalog

/- SOURCE: Jerusalem Talmud Demai 1:2:5.
MODELING: Use Nihumi's report of money in his father's bag and no redemption to test a universal money-availability argument. Derive obligation conclusions only under explicit compliance. -/

def report (p : Person) (available : Prop) (redeemed : Prop) := p=«rebbi-nihumi-b-rebbi-hiyya-b-abba» ∧ available ∧ ¬redeemed

def compliance (redeemed : Prop) (required : Prop) := required → redeemed

theorem counterexampleToConduct (available : Prop) (redeemed : Prop) : report «rebbi-nihumi-b-rebbi-hiyya-b-abba» available redeemed → ¬(available → redeemed) := by
  unfold report at *
  grind

theorem conditionalLegalInference (available : Prop) (redeemed : Prop) (required : Prop) : report «rebbi-nihumi-b-rebbi-hiyya-b-abba» available redeemed → (compliance redeemed required ↔ ¬required) := by
  unfold report compliance at *
  grind

end Talmud.MoneyAndRedemption
