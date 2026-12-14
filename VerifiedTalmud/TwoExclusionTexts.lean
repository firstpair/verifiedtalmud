import VerifiedTalmud.Catalog

namespace Talmud.TwoExclusionTexts
open Catalog

/- SOURCE: Sanhedrin 112b:9.
MODELING: Apply Shmuel’s reading to offerings fit when whole. Redeemed means eligible for redemption when blemished. Only distinguish textual grounds for exclusion. -/

def spoils (p : Person) (offered : Prop) (redeemed : Prop) := p=«shmuel-(amora)» ∧ offered ∧ redeemed

def animals (p : Person) (offered : Prop) (redeemed : Prop) := p=«shmuel-(amora)» ∧ offered ∧ ¬redeemed

theorem partition (offered : Prop) (redeemed : Prop) : ((spoils «shmuel-(amora)» offered redeemed ∨ animals «shmuel-(amora)» offered redeemed) ↔ offered) ∧ ¬(spoils «shmuel-(amora)» offered redeemed ∧ animals «shmuel-(amora)» offered redeemed) := by
  unfold spoils animals at *
  grind

theorem effectOfRedemption (offered : Prop) (redeemed : Prop) : ¬(spoils «shmuel-(amora)» offered redeemed ↔ spoils «shmuel-(amora)» offered (¬redeemed)) ↔ offered := by
  unfold spoils at *
  grind

end Talmud.TwoExclusionTexts
